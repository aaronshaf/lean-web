import Ecma.Gen.Es2026.AnnexB.Program
import Ecma.Lower.Program
import Ecma.Machine.Run
import EcmaEngine.Model

/-!
# The objects of a new realm

CreateIntrinsics (§9.3.2) gives a realm its intrinsic objects "as defined by the specification of each object in clauses" §19 to §28. The
machine makes them in one step from the data of the text (`Ecma.Machine.Realm`). The kernel takes that step and compares every object with its entry:
what kind of object it is, whether it can be called or used with `new`, each internal slot with its value, what it inherits from, and each property with its value and
attributes, in their order. The functions that are created for a property are compared in the same way. So what the text says of an object besides that holds of the object
when it holds of its entry. The global object is not among them: steps of §9.3.3 give it its properties.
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

/-- Whether a value is what a literal of an entry says: a String with these code units, "the Number value for" the number, the object that [[Intrinsics]]
has under the name, or the well-known symbol of the agent. An entry has no other literals. -/
def isLiteral (R : Made M) (l : Lit) (v : Value M) : Bool :=
  match l, v with
  | .undefined, .undefined | .null, .null => true
  | .bool b, .bool b' => b == b'
  | .string s, .str t => M.strUnits t == s.units
  | .number .nan, .num x => decide (M.numView x = .nan)
  | .number (.infinity b), .num x => decide (M.numView x = if b then .negInf else .posInf)
  | .number .negativeZero, .num x => decide (M.numView x = .negZero)
  | .number (.rational n d), .num x => M.numIs x (M.numOf (Prim.ratio n d))
  | .intrinsic x, .obj o => match M.field R.store R.intrinsics x with | .obj o' => Nat.beq o o' | _ => false
  | .symbol x, .sym r => match M.field R.store R.env.agent x with | .sym r' => Nat.beq r r' | _ => false
  | _, _ => false

/-- Whether a slot has what its entry says. ECMA-262's entries only have literals. The Lists, Records and new Symbols that a later text gives its objects are none of
these, and nothing here compares them. -/
def isSlot (R : Made M) (s : SlotValue) (v : Value M) : Bool := match s with | .lit l => isLiteral R l v | _ => false

/-- The internal methods that are an object's own, with their algorithms: all that §10.4 defines for its kind, or those of a built-in function object (§10.3), of which
[[Construct]] is there only for a constructor. The others are those of every ordinary object, and the machine takes them from there. -/
def methodsOf (R : Made M) (i : Intrinsic) : List (Name × Name) :=
  let of (kind : Name) := (R.env.prog.objects.find? kind).getD []
  match i.kind with
  | .ordinary => []
  | .function f => (of n%"built-in function object").filter fun m => f.constructor || !Nat.beq m.1 n%"Construct"
  | .exotic kind => of kind

/-- The internal slots that the entry of an object gives it, with what each has to be, and `own` where the machine keeps its internal methods: the slots that every object
has (§6.1.7.2), those of a built-in function object (§10.3), and those that the entry names. -/
def slotsOf (R : Made M) (i : Intrinsic) (own : List (Name × (Value M → Bool))) : List (Name × (Value M → Bool)) :=
  let function := match i.kind with
    | .function f => [(n%"InitialName", isLiteral R (.string f.name)), (n%"Realm", isSame (.record R.realm)), (n%"Async", isLiteral R (.bool f.async)),
        (n%"Behaviour", isSame (.alg f.alg))]
    | _ => []
  let isNoElements (v : Value M) : Bool := match v with | .list r => Nat.beq (M.length R.store r) 0 | _ => false
  [(n%"Prototype", isLiteral R ((i.prototype.map Lit.intrinsic).getD .null)), (n%"Extensible", isLiteral R (.bool i.extensible))] ++ function ++ own ++
    [(n%"PrivateElements", isNoElements)] ++ i.slots.map fun (f, s) => (f, isSlot R s)

/-- Whether an object has these internal slots and internal methods with these values, and no others. -/
def hasItsSlots (R : Made M) (i : Intrinsic) (o : Ref) : Bool :=
  agree (slotsOf R i ((methodsOf R i).map fun (m, a) => (m, isSame (.alg a)))) (M.fields R.store o)
where
  agree : List (Name × (Value M → Bool)) → List (Name × Value M) → Bool
    | [], [] => true
    | (f, is) :: ss, (g, v) :: vs => Nat.beq f g && is v && agree ss vs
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
  match i.kind with
  | .function f =>
    let given : List PropertyDef := [.data (.string u%"length") (.lit (.number (.rational f.length 1))) false false true,
      .data (.string u%"name") (.lit (.string f.name)) false false true]
    (given.map fun p => (own.find? fun q => keyOf q == keyOf p).getD p) ++ own.filter fun p => !lengthAndName.contains (keyOf p)
  | _ => own

/-- Whether the own properties of an object are these, in this order, with their values and attributes. `isNew` says whether a value is a function that was
created for the property. -/
def hasProperties (R : Made M) (isNew : FunctionObject → Value M → Bool) (o : Ref) (ps : List PropertyDef) : Bool :=
  agree ps (M.propKeys R.store o)
where
  is (p : PropValue) (v : Value M) : Bool := match p with
    | .lit l => isLiteral R l v
    | .function f => isNew f v
    | .globalThis => false
  isAccessor (p : Option PropValue) (v : Value M) : Bool := match p with
    | some p => is p v && hasInternalMethod R.env R.store n%"Call" v
    | none => isLiteral R .undefined v
  isProperty (p : PropertyDef) (key : Key M.toSorts) : Bool := match p, M.prop R.store o key with
    | .data _ v w e c, some (.data v' w' e' c') => is v v'.val && w == w' && e == e' && c == c'
    | .accessor _ g s e c, some (.accessor g' s' e' c') => isAccessor g g'.val && isAccessor s s'.val && e == e' && c == c'
    | _, _ => false
  isKey (k : PropKey) (key : Key M.toSorts) : Bool := match k, key with
    | .string s, .str t => M.strUnits t == s.units
    | .symbol x, .sym r => isLiteral R (.symbol x) (.sym r)
    | _, _ => false
  agree : List PropertyDef → List (Key M.toSorts) → Bool
    | [], [] => true
    | p :: ps, k :: ks => isKey (keyOf p) k && isProperty p k && agree ps ks
    | _, _ => false

/-- What the entry of a function that is created for a property would be: its [[Prototype]] is %Function.prototype%, and it has no other properties than those that
every function has (§10.3, §18). -/
def entryOf (f : FunctionObject) : Intrinsic := { id := f.alg, clause := n%"", kind := .function f, prototype := some n%"Function.prototype" }

/-- Whether a value is such a function. Of its internal methods only [[Call]] and [[Construct]] are its own, so it is an ordinary object. -/
def isNew (R : Made M) (f : FunctionObject) : Value M → Bool
  | .obj o => hasItsSlots R (entryOf f) o && hasProperties R (fun _ _ => false) o (propertiesOf M.has (entryOf f))
  | _ => false

/-- The functions that are created for the properties of an object, as the object has them. -/
def newOnes (R : Made M) (o : Ref) (ps : List PropertyDef) : List Ref := ps.flatMap fun p => match (Prim.keyOf R.env R.store (keyOf p)).key? with
  | some key => match p, M.prop R.store o key with
    | .data _ (.function _) .., some (.data ⟨.obj f, _⟩ ..) => [f]
    | .accessor _ g s .., some (.accessor g' s' ..) => of g g'.val ++ of s s'.val
    | _, _ => []
  | none => []
where
  of : Option PropValue → Value M → List Ref
    | some (.function _), .obj f => [f]
    | _, _ => []

/-- Whether each number is greater than the one before it. -/
def isIncreasing : List Nat → Bool
  | a :: b :: rest => Nat.blt a b && isIncreasing (b :: rest)
  | _ => true

/-- The object of an entry in a realm. -/
def objectOf (R : Made M) (i : Intrinsic) : List Ref := match M.field R.store R.intrinsics i.id with
  | .obj o => [o]
  | _ => []

/-- Whether the object of an entry is what the entry says. -/
def isEntry (R : Made M) (i : Intrinsic) : Bool := match objectOf R i with
  | [o] => isOfItsKind R i o && hasItsSlots R i o && hasProperties R (isNew R) o (propertiesOf M.has i)
  | _ => false

/-- Whether no two of the objects of these entries and of the functions that are created for their properties are the same object: they come one after the other, as they are
created. -/
def areApart (R : Made M) (is : List Intrinsic) : Bool :=
  isIncreasing (is.flatMap (objectOf R) ++ is.flatMap fun i => (objectOf R i).flatMap fun o => newOnes R o (propertiesOf M.has i))

/-- Whether the intrinsic objects of a realm are what these entries say. -/
def isAs (R : Made M) (is : List Intrinsic) : Bool := is.all (isEntry R) && areApart R is

/-- Whether something holds of the realm of a program. -/
def inRealm (M : Model) (P : Notation.Program) (holds : Made M → Bool) : Bool := match make M P with
  | some R => holds R
  | none => false

/-- The entries of a program. -/
def entriesOf (P : Notation.Program) : List Intrinsic := P.intrinsics.toList.map (·.2)

/-- Whether every intrinsic object of a program is what its entry says. -/
def isAsItsData (M : Model) (P : Notation.Program) : Bool :=
  P.intrinsics.toList.all (fun (x, i) => Nat.beq x i.id) && inRealm M P fun R => isAs R (entriesOf P)

/-- The entries from the `40 * k`-th on, 40 of them. -/
def part (k : Nat) (P : Notation.Program) : List Intrinsic := ((entriesOf P).drop (40 * k)).take 40

/-- The kernel keeps what it computes for a theorem until the theorem is done, and all objects at once are more than 2 GB for stock Lean. So the entries are looked at in four
theorems, 40 in each. -/
theorem of_parts {M : Model} {P : Notation.Program} (hk : P.intrinsics.toList.all (fun (x, i) => Nat.beq x i.id) = true) (hn : (entriesOf P).length ≤ 160)
    (h0 : inRealm M P (fun R => (part 0 P).all (isEntry R)) = true) (h1 : inRealm M P (fun R => (part 1 P).all (isEntry R)) = true)
    (h2 : inRealm M P (fun R => (part 2 P).all (isEntry R)) = true) (h3 : inRealm M P (fun R => (part 3 P).all (isEntry R)) = true)
    (ha : inRealm M P (fun R => areApart R (entriesOf P)) = true) : isAsItsData M P = true := by
  have he : entriesOf P = part 0 P ++ (part 1 P ++ (part 2 P ++ part 3 P)) := by
    have h (l : List Intrinsic) (hl : l.length ≤ 160) : l = l.take 40 ++ ((l.drop 40).take 40 ++ ((l.drop 80).take 40 ++ (l.drop 120).take 40)) := by
      have (n : Nat) : (l.drop n).take 40 ++ l.drop (n + 40) = l.drop n := by rw [← List.drop_drop, List.take_append_drop]
      rw [List.take_of_length_le (l := l.drop 120) (by rw [List.length_drop]; omega), this 80, this 40, List.take_append_drop]
    exact h _ hn
  unfold isAsItsData
  rw [hk, Bool.true_and]
  unfold inRealm at *
  cases h : make M P with
  | none => rw [h] at h0; exact h0
  | some R =>
    rw [h] at h0 h1 h2 h3 ha
    have hall : (entriesOf P).all (isEntry R) = true := by
      rw [he, List.all_append, List.all_append, List.all_append]
      exact Bool.and_eq_true_iff.mpr ⟨h0, Bool.and_eq_true_iff.mpr ⟨h1, Bool.and_eq_true_iff.mpr ⟨h2, h3⟩⟩⟩
    exact Bool.and_eq_true_iff.mpr ⟨hall, ha⟩

/-- With Annex B, in the profile of V8. -/
theorem annexB0 : inRealm (model .v8) Ecma.Gen.Es2026.AnnexB.program (fun R => (part 0 Ecma.Gen.Es2026.AnnexB.program).all (isEntry R)) = true := by decide +kernel
theorem annexB1 : inRealm (model .v8) Ecma.Gen.Es2026.AnnexB.program (fun R => (part 1 Ecma.Gen.Es2026.AnnexB.program).all (isEntry R)) = true := by decide +kernel
theorem annexB2 : inRealm (model .v8) Ecma.Gen.Es2026.AnnexB.program (fun R => (part 2 Ecma.Gen.Es2026.AnnexB.program).all (isEntry R)) = true := by decide +kernel
theorem annexB3 : inRealm (model .v8) Ecma.Gen.Es2026.AnnexB.program (fun R => (part 3 Ecma.Gen.Es2026.AnnexB.program).all (isEntry R)) = true := by decide +kernel
theorem annexB : isAsItsData (model .v8) Ecma.Gen.Es2026.AnnexB.program = true :=
  of_parts (by decide +kernel) (by decide +kernel) annexB0 annexB1 annexB2 annexB3 (by decide +kernel)

/-- Without it, in that of the text. -/
theorem es2026_0 : inRealm (model .strictSpec) Ecma.Gen.Es2026.program (fun R => (part 0 Ecma.Gen.Es2026.program).all (isEntry R)) = true := by decide +kernel
theorem es2026_1 : inRealm (model .strictSpec) Ecma.Gen.Es2026.program (fun R => (part 1 Ecma.Gen.Es2026.program).all (isEntry R)) = true := by decide +kernel
theorem es2026_2 : inRealm (model .strictSpec) Ecma.Gen.Es2026.program (fun R => (part 2 Ecma.Gen.Es2026.program).all (isEntry R)) = true := by decide +kernel
theorem es2026_3 : inRealm (model .strictSpec) Ecma.Gen.Es2026.program (fun R => (part 3 Ecma.Gen.Es2026.program).all (isEntry R)) = true := by decide +kernel
theorem es2026 : isAsItsData (model .strictSpec) Ecma.Gen.Es2026.program = true :=
  of_parts (by decide +kernel) (by decide +kernel) es2026_0 es2026_1 es2026_2 es2026_3 (by decide +kernel)

/-- spec 010 FR5, FR12 (§9.3.2, §10.3, §18): the intrinsic objects of a new realm are what their entries say, with Annex B and without: their kind,
their internal slots with the values, what they inherit from, and their properties with the values and attributes. A function that is created for a property is what
CreateBuiltinFunction makes of its entry, down to its *"length"* and *"name"*, and no two of all these objects are the same one. -/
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

/-- spec 010 FR12 (§19.3, §26.1.1, §26.2.1): "is the initial value of the *"WeakRef"* property of the global object", and so for each constructor that ES2026 lists for the global object
in §19.3: the property with its name has the intrinsic object, and is not enumerable. -/
theorem constructors_are_global : programs.all (fun P => (typedArrays ++ nativeErrors ++ [n%"Array", n%"ArrayBuffer", n%"BigInt", n%"Boolean", n%"DataView", n%"Date", n%"Error",
    n%"FinalizationRegistry", n%"Function", n%"Iterator", n%"Map", n%"Number", n%"Object", n%"Promise", n%"Proxy", n%"RegExp", n%"Set", n%"SharedArrayBuffer", n%"String",
    n%"Symbol", n%"WeakMap", n%"WeakRef", n%"WeakSet"]).all fun x => P.globals.any fun
      | .data (.string s) (.lit (.intrinsic y)) true false true => Nat.beq x y && s.units == Name.bytes x
      | _ => false) = true := by decide +kernel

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

/-- The names of the internal slots of an entry: those of `slotsOf`. -/
def slotNames (i : Intrinsic) : List Name :=
  [n%"Prototype", n%"Extensible"] ++ (if isFunction i then [n%"InitialName", n%"Realm", n%"Async", n%"Behaviour"] else []) ++
    [n%"PrivateElements"] ++ i.slots.map (·.1)

/-- They are. -/
theorem slotNames_eq {M : Model} (R : Made M) (i : Intrinsic) : (slotsOf R i []).map (·.1) = slotNames i := by
  obtain ⟨id, clause, kind, prototype, extensible, slots, properties⟩ := i
  cases kind <;> simp [slotsOf, slotNames, isFunction, Function.comp_def]

/-- The internal slots that make an object a Boolean, a Date, a Map, …: those that a constructor gives its instances. -/
def slotsOfInstances : List Name := [n%"BooleanData", n%"SymbolData", n%"ErrorData", n%"NumberData", n%"BigIntData", n%"DateValue", n%"StringData",
  n%"RegExpMatcher", n%"OriginalSource", n%"OriginalFlags", n%"RegExpRecord", n%"ViewedArrayBuffer", n%"TypedArrayName", n%"ContentType", n%"ByteLength",
  n%"ByteOffset", n%"ArrayLength", n%"MapData", n%"SetData", n%"WeakMapData", n%"WeakSetData", n%"ArrayBufferData", n%"ArrayBufferByteLength",
  n%"ArrayBufferDetachKey", n%"ArrayBufferMaxByteLength", n%"ArrayBufferByteLengthData", n%"DataView", n%"WeakRefTarget", n%"Cells", n%"CleanupCallback",
  n%"PromiseState", n%"PromiseResult", n%"PromiseFulfillReactions", n%"PromiseRejectReactions", n%"PromiseIsHandled", n%"ECMAScriptCode",
  n%"GeneratorState", n%"GeneratorContext", n%"GeneratorBrand", n%"AsyncGeneratorState", n%"AsyncGeneratorContext", n%"AsyncGeneratorQueue"]

/-- spec 010 FR12 (§20 to §27): "is not a Date instance and does not have a [[DateValue]] internal slot", and so for the other prototypes: no intrinsic object
has a slot that makes an object an instance of something, but %Boolean.prototype%, %Number.prototype% and %String.prototype% (§20.3.3, §21.1.3, §22.1.3). -/
theorem prototypes_are_no_instances : holds (fun i => (slotNames i).all fun f => !slotsOfInstances.contains f ||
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

/-- Three objects of a realm, in the order of their names: one that inherits from the next one, has a slot and all sorts of properties, that one, and a constructor
whose *"prototype"* is the first. `sit` and the getter of `size` are functions that are created for a property. -/
def few : List Intrinsic := [
  { id := n%"Hat", clause := n%"test", kind := .ordinary, prototype := some n%"Function.prototype", slots := [(n%"Size", .lit (.number (.rational 7 1)))],
    properties := [.data (.string u%"brim") (.lit (.bool true)) true false true, .data (.string u%"maker") (.lit (.intrinsic n%"Make")) true false true,
      .data (.string u%"sit") (.function { alg := n%"Sit", length := 1, name := u%"sit" }) true false true,
      .accessor (.string u%"size") (some (.function { alg := n%"Size", length := 0, name := u%"get size" })) none false true] },
  { id := n%"Make", clause := n%"test", kind := .function { alg := n%"Make", length := 1, name := u%"Hat", constructor := true },
    prototype := some n%"Function.prototype", properties := [.data (.string u%"prototype") (.lit (.intrinsic n%"Hat")) false false false] },
  { id := n%"Function.prototype", clause := n%"test", kind := .ordinary, prototype := none }]

/-- The realm that is made of them. -/
def madeOfFew : Option (Made (model .strictSpec)) := make _ { intrinsics := .ofEntries (few.map fun i => (i.id, i)), objects := Ecma.Gen.Es2026.program.objects }

/-- Whether the realm is as the entries say, when one of them is another one. -/
def isAsWith (x : Name) (change : Intrinsic → Intrinsic) : Option Bool :=
  madeOfFew.map fun R => isAs R (few.map fun i => if Nat.beq i.id x then change i else i)

/-- The same, with another property in the place of the first object's `n`-th. -/
def isAsWithProperty (n : Nat) (p : PropertyDef) : Option Bool := isAsWith n%"Hat" fun i => { i with properties := i.properties.set n p }

/-- Whether a realm is still as the entries say after a change of the function that was created for `sit`. -/
def isAsAfter (change : (model .strictSpec).Store → Ref → (model .strictSpec).Store) : Option Bool :=
  madeOfFew.bind fun R => match few with
    | hat :: _ => match objectOf R hat with
      | [o] => match newOnes R o hat.properties with
        | sit :: _ => some (isAs { R with store := change R.store sit } few)
        | [] => none
      | _ => none
    | [] => none

/-- spec 010 FR12, spec 005 FR13 (§9.3.2): the comparison of `objects_are_their_entries` refuses an object with another [[Prototype]] or [[Extensible]], one slot too many
or too few or with another value; one more property, one less, two in the other order, another attribute; one that is a function where the entry says that it is none,
and one that constructs where the entry doesn't. -/
theorem other_objects_are_refused : isAsWith n%"Hat" id = some true ∧
    isAsWith n%"Hat" (fun i => { i with prototype := none }) = some false ∧ isAsWith n%"Hat" (fun i => { i with prototype := some n%"Make" }) = some false ∧
    isAsWith n%"Hat" (fun i => { i with extensible := false }) = some false ∧ isAsWith n%"Hat" (fun i => { i with slots := [] }) = some false ∧
    isAsWith n%"Hat" (fun i => { i with slots := (n%"Colour", .lit .undefined) :: i.slots }) = some false ∧
    isAsWith n%"Hat" (fun i => { i with slots := [(n%"Size", .lit (.number (.rational 8 1)))] }) = some false ∧
    isAsWith n%"Hat" (fun i => { i with properties := i.properties.drop 1 }) = some false ∧
    isAsWith n%"Hat" (fun i => { i with properties := i.properties.reverse }) = some false ∧
    isAsWith n%"Hat" (fun i => { i with properties := i.properties ++ [.data (.string u%"more") (.lit .undefined) true true true] }) = some false ∧
    isAsWithProperty 0 (.data (.string u%"brim") (.lit (.bool true)) true true true) = some false ∧
    isAsWith n%"Hat" (fun i => { i with kind := .function { alg := n%"Hat", length := 0, name := u%"", constructor := false } }) = some false ∧
    isAsWith n%"Make" (fun i => { i with kind := .function { alg := n%"Make", length := 1, name := u%"Hat", constructor := false } }) = some false ∧
    isAsWith n%"Make" (fun i => { i with kind := .ordinary }) = some false := by decide +kernel

/-- spec 010 FR12, spec 005 FR13 (§9.3.2, §10.3): it refuses another value of a property: another literal, another object, no function, a function with another *"length"*,
*"name"*, algorithm or [[Async]], one that is a constructor, a getter that is another one or that isn't there, and a setter. -/
theorem other_values_are_refused :
    let sit (f : FunctionObject) : PropertyDef := .data (.string u%"sit") (.function f) true false true
    isAsWithProperty 0 (.data (.string u%"brim") (.lit (.bool false)) true false true) = some false ∧
    isAsWithProperty 1 (.data (.string u%"maker") (.lit (.intrinsic n%"Function.prototype")) true false true) = some false ∧
    isAsWithProperty 2 (sit { alg := n%"Sit", length := 1, name := u%"sit" }) = some true ∧
    isAsWithProperty 2 (.data (.string u%"sit") (.lit .undefined) true false true) = some false ∧
    [{ alg := n%"Sit", length := 7, name := u%"sit" }, { alg := n%"Sit", length := 1, name := u%"stand" }, { alg := n%"Stand", length := 1, name := u%"sit" },
      { alg := n%"Sit", length := 1, name := u%"sit", constructor := true }, { alg := n%"Sit", length := 1, name := u%"sit", async := true }].all
        (fun f => isAsWithProperty 2 (sit f) == some false) = true ∧
    [(some (.function { alg := n%"Size", length := 0, name := u%"size" }), none), (none, none),
      (some (.function { alg := n%"Size", length := 0, name := u%"get size" }), some (.function { alg := n%"Size", length := 1, name := u%"set size" }))].all
        (fun (g, s) => isAsWithProperty 3 (.accessor (.string u%"size") g s false true) == some false) = true := by decide +kernel

/-- spec 010 FR12, spec 005 FR13 (§10.3.4): it refuses a realm in which a function that was created for a property has *null* in [[Prototype]], *false* in [[Extensible]], a
*"length"* of 7, another realm, or a property more; and one in which two properties have the same function. -/
theorem other_functions_are_refused :
    let M := model .strictSpec
    let length (n : Nat) : Property M.toSorts := .data (.num (M.numOf (.int n))) false false true
    isAsAfter (fun σ _ => σ) = some true ∧ isAsAfter (fun σ f => M.setField σ f n%"Prototype" .null) = some false ∧
    isAsAfter (fun σ f => M.setField σ f n%"Extensible" (.bool false)) = some false ∧
    isAsAfter (fun σ f => M.setProp σ f (.str (M.strLit u%"length")) (length 1)) = some true ∧
    isAsAfter (fun σ f => M.setProp σ f (.str (M.strLit u%"length")) (length 7)) = some false ∧
    isAsAfter (fun σ f => M.setField σ f n%"Realm" .undefined) = some false ∧
    isAsAfter (fun σ f => M.setProp σ f (.str (M.strLit u%"more")) (length 1)) = some false ∧
    isIncreasing [1, 2, 2] = false ∧ isIncreasing [2, 1] = false ∧ isIncreasing [1, 2, 3] = true := by decide +kernel

end EcmaEngine.RealmTest

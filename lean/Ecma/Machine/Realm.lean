import Ecma.Machine.Eval

/-!
# The intrinsic objects of a realm

CreateIntrinsics (§9.3.2) sets the fields of a realm's [[Intrinsics]] to new objects "fully and recursively
populated with property values as defined by the specification of each object in clauses 19 through 28". That
is one step of the text, and one step of the machine: the objects are made from the program's tables. Every
object is created before any property is, so the tables can refer to each other in any order.

A built-in function is what CreateBuiltinFunction (§10.3.4) makes of its table entry: "All values that are
built-in function objects are created by performing CreateBuiltinFunction".
-/

namespace Ecma.Machine.Realm

open Notation

variable {M : Model}

/-- Goes on with the store after a step that gives no value. -/
def next (k : M.Store → Res M Unit) : Res M Unit → Res M Unit
  | .ok _ σ => k σ
  | .fail why σ => .fail why σ

/-- The internal methods of a kind of object, as fields. -/
def methodsOf (E : Env M) (kind : Name) : List (Name × Value M) :=
  match E.prog.objects.find? kind with
  | some ms => ms.map fun (m, a) => (m, .alg a)
  | none => []

/-- The internal methods of a built-in function object (§10.3): [[Construct]] only for a constructor. -/
def functionMethods (E : Env M) (isConstructor : Bool) : List (Name × Value M) :=
  let call := (n%"Call", Prim.methodOf E n%"built-in function object" n%"Call")
  match isConstructor with
  | true => [call, (n%"Construct", Prim.methodOf E n%"built-in function object" n%"Construct")]
  | false => [call]

/-- The internal slots and methods of a built-in function object (§10.3.4). -/
def functionFields (E : Env M) (realm : Ref) (proto : Value M) (f : FunctionObject) :
    List (Name × Value M) :=
  [(n%"Prototype", proto), (n%"Extensible", .bool true), (n%"InitialName", .str (M.strLit f.name)),
    (n%"Realm", .record realm), (n%"Async", .bool f.async), (n%"Behaviour", .alg f.alg)] ++
    functionMethods E f.constructor

/-- The *"length"* and *"name"* properties of a built-in function: SetFunctionLength (§10.2.10), then
SetFunctionName (§10.2.9). -/
def nameFunction (o : Ref) (f : FunctionObject) (σ : M.Store) : M.Store :=
  M.setProp
    (M.setProp σ o (.str (M.strLit u%"length"))
      (.data (.num (M.numOf (.int f.length))) false false true))
    o (.str (M.strLit u%"name")) (.data (.str (M.strLit f.name)) false false true)

/-- A new built-in function object. -/
def newFunction (E : Env M) (realm : Ref) (proto : Value M) (f : FunctionObject) (σ : M.Store) :
    Ref × M.Store :=
  match M.alloc σ n%"Object" (functionFields E realm proto f) with
  | (o, σ) => (o, nameFunction o f σ)

/-! ## The objects -/

/-- A new object for a table entry, without its prototype and the values of its other slots. -/
def newIntrinsic (E : Env M) (realm : Ref) (i : Intrinsic) (σ : M.Store) : Ref × M.Store :=
  match i.kind with
  | .ordinary => M.alloc σ n%"Object" [(n%"Prototype", .null), (n%"Extensible", .bool i.extensible)]
  | .function f => match newFunction E realm .null f σ with
    | (o, σ) => (o, M.setField σ o n%"Extensible" (.bool i.extensible))
  | .exotic kind => M.alloc σ n%"Object"
      ([(n%"Prototype", .null), (n%"Extensible", .bool i.extensible)] ++ methodsOf E kind)

/-- Creates the object of each entry, and makes it the field of the Record `is` with the entry's name. -/
def createObjects (E : Env M) (realm is : Ref) : List Intrinsic → M.Store → M.Store
  | [], σ => σ
  | i :: rest, σ => match newIntrinsic E realm i σ with
    | (o, σ) => createObjects E realm is rest (M.setField σ is i.id (.obj o))

/-! ## Their properties -/

/-- The intrinsic with a name, now that all of them exist. -/
def reference (is : Ref) (x : Name) (σ : M.Store) : Res M (Value M) :=
  match M.field σ is x with
  | .absent => .fail (.unsupported x) σ
  | v => .ok v σ

/-- The value a table gives: an intrinsic of this realm, or a literal. -/
def tableLiteral (E : Env M) (is : Ref) (l : Lit) (σ : M.Store) : Res M (Value M) :=
  match l with
  | .intrinsic x => reference is x σ
  | l => readLiteral (Prim.literal E σ l) σ

/-- The value of a property a table defines; a function object is created for it. -/
def tableValue (E : Env M) (realm is : Ref) (v : PropValue) (σ : M.Store) : Res M (Value M) :=
  match v with
  | .lit l => tableLiteral E is l σ
  | .function f => match M.field σ is n%"Function.prototype" with
    | .absent => .fail (.unsupported n%"Function.prototype") σ
    | proto => match newFunction E realm proto f σ with
      | (o, σ) => .ok (.obj o) σ
  | .globalThis => .fail (.stuck n%"globalThis") σ

/-- The value of the getter or setter of an accessor property; *undefined* when the table has none. -/
def accessorValue (E : Env M) (realm is : Ref) (v : Option PropValue) (σ : M.Store) : Res M (Value M) :=
  match v with
  | some v => tableValue E realm is v σ
  | none => .ok .undefined σ

/-- The key of a table entry; `none` for a symbol the program does not have. -/
def tableKey (E : Env M) (σ : M.Store) (k : PropKey) : Option (Key M.toSorts) :=
  (Prim.keyOf E σ k).key?

/-- Defines a property with a value on the object at `o`. -/
def defineWith (E : Env M) (o : Ref) (k : PropKey) (p : Value M → Property M.toSorts) :
    Res M (Value M) → Res M Unit
  | .ok v σ => match tableKey E σ k with
    | some key => .ok () (M.setProp σ o key (p v))
    | none => .fail (.unsupported n%"property key") σ
  | .fail why σ => .fail why σ

/-- Defines an accessor property, when its getter exists and its setter is still to be made. -/
def defineAccessor (E : Env M) (realm is o : Ref) (k : PropKey) (set : Option PropValue)
    (enumerable configurable : Bool) : Res M (Value M) → Res M Unit
  | .ok g σ => defineWith E o k (fun s => .accessor g s enumerable configurable)
      (accessorValue E realm is set σ)
  | .fail why σ => .fail why σ

/-- Defines a property of the object at `o`. -/
def defineProperty (E : Env M) (realm is o : Ref) (σ : M.Store) : PropertyDef → Res M Unit
  | .data k v w e c => defineWith E o k (fun v => .data v w e c) (tableValue E realm is v σ)
  | .accessor k g s e c => defineAccessor E realm is o k s e c (accessorValue E realm is g σ)

/-- Defines the properties of the object at `o`, in the order of the table. -/
def defineProperties (E : Env M) (realm is o : Ref) : List PropertyDef → M.Store → Res M Unit
  | [], σ => .ok () σ
  | p :: ps, σ => next (defineProperties E realm is o ps) (defineProperty E realm is o σ p)

/-- Sets a field of the object at `o` to a value. -/
def setTo (o : Ref) (f : Name) : Res M (Value M) → Res M Unit
  | .ok v σ => .ok () (M.setField σ o f v)
  | .fail why σ => .fail why σ

/-- Sets internal slots of the object at `o`. -/
def setSlots (E : Env M) (is o : Ref) : List (Name × Lit) → M.Store → Res M Unit
  | [], σ => .ok () σ
  | (f, l) :: rest, σ => next (setSlots E is o rest) (setTo o f (tableLiteral E is l σ))

/-- Sets the [[Prototype]] of the object at `o`. -/
def setPrototype (is o : Ref) (p : Option Name) (σ : M.Store) : Res M Unit :=
  match p with
  | none => .ok () σ
  | some x => setTo o n%"Prototype" (reference is x σ)

/-- Gives the object of an entry its prototype, slots and properties. -/
def populate (E : Env M) (realm is : Ref) (i : Intrinsic) (σ : M.Store) : Res M Unit :=
  match M.field σ is i.id with
  | .obj o => next (defineProperties E realm is o i.properties)
      (next (setSlots E is o i.slots) (setPrototype is o i.prototype σ))
  | _ => .fail (.stuck i.id) σ

/-- `populate` for each entry. -/
def populateAll (E : Env M) (realm is : Ref) : List Intrinsic → M.Store → Res M Unit
  | [], σ => .ok () σ
  | i :: rest, σ => next (populateAll E realm is rest) (populate E realm is i σ)

/-- Creates the intrinsic objects of the realm at `realm`, whose [[Intrinsics]] is the Record at `is`. -/
def createIntrinsics (E : Env M) (realm is : Ref) (σ : M.Store) : Res M Unit :=
  populateAll E realm is E.prog.intrinsics (createObjects E realm is E.prog.intrinsics σ)

end Ecma.Machine.Realm

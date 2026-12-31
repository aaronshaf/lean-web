import Ecma.Lower.Table
import Ecma.Machine.Eval

/-!
# The intrinsic objects of a realm

CreateIntrinsics (§9.3.2) sets the fields of a realm's [[Intrinsics]] to new objects "fully and recursively
populated with property values as defined by the specification of each object in clauses 19 through 28". That
is one step of the text, and one step of the machine: the objects are made from the program's tables. Every
object is created before any property is, so the tables can refer to each other in any order.

A built-in function is what CreateBuiltinFunction (§10.3.4) makes of its table entry: "All values that are
built-in function objects are created by performing CreateBuiltinFunction".

There are about a thousand objects, and the kernel makes them in one step (spec 011 FR14). So an object gets all of its
slots in one write and all of its properties in another, and the intrinsics are looked up in a table of their own.
-/

namespace Ecma.Machine.Realm

open Notation

variable {M : Model}

/-- Goes on after a step that gives a value. -/
def bind {α β : Type} (k : α → M.Store → Res M β) : Res M α → Res M β
  | .ok a σ => k a σ
  | .fail why σ => .fail why σ

/-! ## Functions -/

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

/-- The [[InitialName]] of a function of a table: its name, and for a getter or setter that has the prefix only where the implementation keeps it (§10.2.9). -/
def initialName (f : FunctionObject) : M.Str :=
  match M.keepsPrefix f.alg with
  | true => M.strLit f.name
  | false => M.strOfUnits (Prim.withoutPrefix f.name.units)

/-- The internal slots and methods of a built-in function object (§10.3.4). -/
def functionFields (E : Env M) (realm : Ref) (proto : Value M) (extensible : Bool) (f : FunctionObject) :
    List (Name × Value M) :=
  [(n%"Prototype", proto), (n%"Extensible", .bool extensible), (n%"InitialName", .str (initialName f)),
    (n%"Realm", .record realm), (n%"Async", .bool f.async), (n%"Behaviour", .alg f.alg)] ++
    functionMethods E f.constructor

/-- The *"length"* and *"name"* properties of a built-in function: SetFunctionLength (§10.2.10), then
SetFunctionName (§10.2.9). -/
def functionProperties (f : FunctionObject) : List (Key M.toSorts × Property M.toSorts) :=
  [(.str (M.strLit u%"length"), .data (.num (M.numOf (.int f.length))) false false true),
    (.str (M.strLit u%"name"), .data (.str (M.strLit f.name)) false false true)]

/-- A new built-in function object. -/
def newFunction (E : Env M) (realm : Ref) (proto : Value M) (extensible : Bool) (f : FunctionObject) (σ : M.Store) :
    Ref × M.Store :=
  match Prim.createObject (functionFields E realm proto extensible f) σ with
  | (o, σ) => (o, M.setProps σ o (functionProperties f))

/-! ## The objects -/

/-- A new object for a table entry, without its prototype and the values of its other slots. -/
def newIntrinsic (E : Env M) (realm : Ref) (i : Intrinsic) (σ : M.Store) : Ref × M.Store :=
  match i.kind with
  | .ordinary => Prim.createObject [(n%"Prototype", .null), (n%"Extensible", .bool i.extensible)] σ
  | .function f => newFunction E realm .null i.extensible f σ
  | .exotic kind => Prim.createObject
      ([(n%"Prototype", .null), (n%"Extensible", .bool i.extensible)] ++ methodsOf E kind) σ

/-- Creates the object of each entry. They come back under the names of their entries, after `made`, which has the last
one first. -/
def createObjects (E : Env M) (realm : Ref) : List Intrinsic → (made : List (Name × Value M)) → M.Store →
    List (Name × Value M) × M.Store
  | [], made, σ => (made.reverse, σ)
  | i :: rest, made, σ => match newIntrinsic E realm i σ with
    | (o, σ) => createObjects E realm rest ((i.id, .obj o) :: made) σ

/-! ## Their properties -/

/-- What the properties of a realm's intrinsics are made with. -/
structure Making (M : Model) where
  env : Env M
  /-- The Realm Record. -/
  realm : Ref
  /-- The intrinsics, by name. -/
  objects : NameMap (Value M)
  /-- %Function.prototype%, if the program has it: the [[Prototype]] of the functions that have no name of their own. -/
  functionPrototype : Option (Value M)

/-- The intrinsic with a name, now that all of them exist. -/
def reference (K : Making M) (x : Name) (σ : M.Store) : Res M (Value M) :=
  match K.objects.find? x with
  | some v => .ok v σ
  | none => .fail (.unsupported x) σ

/-- The value a table gives: an intrinsic of this realm, or a literal. -/
def tableLiteral (K : Making M) (l : Lit) (σ : M.Store) : Res M (Value M) :=
  match l with
  | .intrinsic x => reference K x σ
  | l => readLiteral (Prim.literal K.env σ l) σ

/-- The value of a property a table defines; a function object is created for it. -/
def tableValue (K : Making M) (v : PropValue) (σ : M.Store) : Res M (Value M) :=
  match v with
  | .lit l => tableLiteral K l σ
  | .function f => match K.functionPrototype with
    | some proto => match newFunction K.env K.realm proto true f σ with
      | (o, σ) => .ok (.obj o) σ
    | none => .fail (.unsupported n%"Function.prototype") σ
  | .globalThis => .fail (.stuck n%"globalThis") σ

/-- The value of the getter or setter of an accessor property; *undefined* when the table has none. -/
def accessorValue (K : Making M) (v : Option PropValue) (σ : M.Store) : Res M (Value M) :=
  match v with
  | some v => tableValue K v σ
  | none => .ok .undefined σ

/-- The key and the attributes of a table entry; a symbol the program does not have is no key. -/
def property (K : Making M) (k : PropKey) (p : Property M.toSorts) (σ : M.Store) :
    Res M (Key M.toSorts × Property M.toSorts) :=
  match (Prim.keyOf K.env σ k).key? with
  | some key => .ok (key, p) σ
  | none => .fail (.unsupported n%"property key") σ

/-- A value of a table as one of the language, which is what a property can have (§6.2). -/
def language : Res M (Value M) → Res M (LanguageValue M.toSorts) := bind fun v σ => match v.language? with
  | some v => .ok v σ
  | none => .fail (.stuck n%"no language value") σ

/-- The property that a table entry describes. The functions it needs are created. -/
def tableProperty (K : Making M) (σ : M.Store) : PropertyDef → Res M (Key M.toSorts × Property M.toSorts)
  | .data k v w e c => bind (fun v => property K k (.data v w e c)) (language (tableValue K v σ))
  | .accessor k g s e c => bind (fun g => bind (fun s => property K k (.accessor g s e c)) ∘ language ∘ accessorValue K s)
      (language (accessorValue K g σ))
  | .only .. => .fail (.stuck n%"property") σ

/-- The properties that table entries describe, in the order of the table, after `made`, which has the last one
first. Those that the profile does not have are left out. -/
def tableProperties (K : Making M) : List PropertyDef → (made : List (Key M.toSorts × Property M.toSorts)) → M.Store →
    Res M (List (Key M.toSorts × Property M.toSorts))
  | [], made, σ => .ok made.reverse σ
  | p :: ps, made, σ => match p.under M.has with
    | some p => bind (fun q => tableProperties K ps (q :: made)) (tableProperty K σ p)
    | none => tableProperties K ps made σ

mutual

/-- The value of an internal slot: Lists, Records and Symbols are created for it. -/
def slotValue (K : Making M) : SlotValue → M.Store → Res M (Value M)
  | .lit l, σ => tableLiteral K l σ
  | .list vs, σ => bind Prim.newList (slotValues K vs σ)
  | .record fields vs, σ => makeRecord n%"Record" fields (slotValues K vs σ)
  | .newSymbol description, σ => Prim.newSymbol K.env [.str (M.strLit description)] σ
  | .implementation name, σ => match M.implementation name [] σ with
    | some (.ok (v, σ)) => .ok v σ
    -- A Record whose fields are asked for one by one. A slot does not have to be read; whoever asks it for a field is told what is missing.
    | _ => makeRecord n%"Record" [Prim.askedBy] (.ok [.enum name] σ)

def slotValues (K : Making M) : List SlotValue → M.Store → Res M (List (Value M))
  | [], σ => .ok [] σ
  | v :: vs, σ => bind (fun v σ => bind (fun vs => .ok (v :: vs)) (slotValues K vs σ)) (slotValue K v σ)

end

/-- The values of internal slots, after `made`, which has the last one first. -/
def tableSlots (K : Making M) : List (Name × SlotValue) → (made : List (Name × Value M)) → M.Store →
    Res M (List (Name × Value M))
  | [], made, σ => .ok made.reverse σ
  | (f, v) :: rest, made, σ => bind (fun v => tableSlots K rest ((f, v) :: made)) (slotValue K v σ)

/-- The [[Prototype]] of an entry, as the first of its slots; *null* is there already. -/
def prototypeSlot (K : Making M) (p : Option Name) (σ : M.Store) : Res M (List (Name × Value M)) :=
  match p with
  | none => .ok [] σ
  | some x => bind (fun v => .ok [(n%"Prototype", v)]) (reference K x σ)

/-- Gives the object at `o` the slots and the properties of its entry. -/
def fill (K : Making M) (i : Intrinsic) (o : Ref) (σ : M.Store) : Res M Unit :=
  bind (fun slots σ => bind (fun ps σ => .ok () (M.setProps (M.setFields σ o slots) o ps))
      (tableProperties K i.properties [] σ))
    (bind (tableSlots K i.slots) (prototypeSlot K i.prototype σ))

/-- `fill` for each entry. -/
def fillAll (K : Making M) : List Intrinsic → M.Store → Res M Unit
  | [], σ => .ok () σ
  | i :: rest, σ => match K.objects.find? i.id with
    | some (.obj o) => bind (fun _ => fillAll K rest) (fill K i o σ)
    | _ => .fail (.stuck i.id) σ

/-- Creates the intrinsic objects of the realm at `realm`, whose [[Intrinsics]] is the Record at `is`. -/
def createIntrinsics (E : Env M) (realm is : Ref) (σ : M.Store) : Res M Unit :=
  match createObjects E realm E.prog.intrinsics [] σ with
  | (made, σ) =>
    let objects := NameMap.ofEntries made
    fillAll ⟨E, realm, objects, objects.find? n%"Function.prototype"⟩ E.prog.intrinsics (M.setFields σ is made)

end Ecma.Machine.Realm

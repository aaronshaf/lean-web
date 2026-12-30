import EcmaEngine.FunctionsTest
import EcmaEngine.KernelProgram

/-!
# What CreateBuiltinFunction creates (§10.3.4)

How `BuiltinFunctionTest` compares the function that a new realm makes with the object that CreateBuiltinFunction creates for it: their slots and internal methods with the
values, and their properties with the attributes and in their order. The kernel does so for the 588 functions 40 at a time, in modules that are checked beside each other: one
after the other they take stock Lean two and a half minutes. -/

namespace EcmaEngine.BuiltinFunctionTest

open Ecma Ecma.Notation Machine EcmaEngine.FunctionsTest

abbrev M : Model := model .v8

/-- CreateBuiltinFunction and what it calls, with what a program says of the objects. Of the functions themselves only counts whether each is a constructor. -/
def parts (P : Notation.Program) : Notation.Program :=
  let used := [n%"CreateBuiltinFunction", n%"SetFunctionLength", n%"SetFunctionName", n%"DefinePropertyOrThrow", n%"OrdinaryDefineOwnProperty",
    n%"ValidateAndApplyPropertyDescriptor", n%"IsCompatiblePropertyDescriptor", n%"OrdinaryGetOwnProperty", n%"IsAccessorDescriptor", n%"IsDataDescriptor",
    n%"IsGenericDescriptor", n%"ordinary object.[[GetOwnProperty]]", n%"ordinary object.[[DefineOwnProperty]]", n%"ordinary object.[[IsExtensible]]",
    n%"OrdinaryIsExtensible", n%"IsExtensible", n%"NormalCompletion", n%"SameValue", n%"IsStrictlyEqual"]
  let behaviour (f : FunctionObject) : Alg :=
    { id := f.alg, clause := n%"", kind := if f.constructor then .builtinConstructor else .builtinFunction, body := .steps [] }
  { algs := .ofEntries ((used.filterMap P.algs.find?).map (fun a => (a.id, a)) ++ (functions P).map fun (_, _, f) => (f.alg, behaviour f)),
    objects := P.objects, slots := P.slots, symbols := P.symbols }

/-- The _name_ and the _prefix_ for a function: "get size" is "size" with the prefix "get" (§18). -/
def nameAndPrefix (p : Place) (f : FunctionObject) : Utf16 × Option Utf16 := match p with
  | .value _ => (f.name, none)
  | .get _ => (.ofUnits (f.name.units.drop 4), some u%"get")
  | .set _ => (.ofUnits (f.name.units.drop 4), some u%"set")

/-- An agent, and a realm with a prototype for functions. -/
structure Where where
  agent : Ref
  realm : Ref
  proto : Value M
  store : M.Store

def place (Q : Machine.Program) : Where :=
  match createAgent Q M 0 none M.empty with
  | (agent, σ) => match M.alloc σ n%"Realm Record" [] with
    | (realm, σ) => match Machine.Prim.createObject [(n%"Prototype", .null), (n%"Extensible", .bool true)] σ with
      | (o, σ) => ⟨agent, realm, .obj o, σ⟩

/-- What the operation creates for a function: the object, and the store. -/
def created (Q : Machine.Program) (w : Where) (p : Place) (f : FunctionObject) : Option (Ref × M.Store) :=
  let (name, pre) := nameAndPrefix p f
  match M.alloc w.store n%"List" [] with
  | (slots, σ) =>
    let args : List (Value M) := [.alg f.alg, .math (.int f.length), .str (M.strLit name), .list slots, .record w.realm, w.proto,
      match pre with | some x => .str (M.strLit x) | none => .absent, .bool f.async]
    match activate Q n%"CreateBuiltinFunction" args σ with
    | .ok (frame, σ) => match run 1000 Q KernelTest.host ⟨[frame], [], w.agent, σ, (), 0⟩ [] with
      | .done (.obj o) c _ => some (o, c.store)
      | _ => none
    | .error _ => none

/-- Whether two objects have the same slots and internal methods with the same values, in some order, and the same properties in the same order. [[PrivateElements]] is an empty List
of each. -/
def areAlike (o : Ref) (σ : M.Store) (o' : Ref) (σ' : M.Store) : Bool :=
  let has (fs : List (Name × Value M)) (σ : M.Store) (f : Name) (v : Value M) : Bool := fs.any fun (g, w) => Nat.beq f g && match v, w with
    | .list _, .list r => Nat.beq f n%"PrivateElements" && M.length σ r == 0
    | _, _ => isSame v w
  let keys (o : Ref) (σ : M.Store) := M.propKeys σ o
  let isSameProperty : Option (Property M.toSorts) → Option (Property M.toSorts) → Bool := fun
    | some (.data v w e c), some (.data v' w' e' c') => isSame v.val v'.val && w == w' && e == e' && c == c'
    | _, _ => false
  (M.fields σ o).length == (M.fields σ' o').length && (M.fields σ o).all (fun (f, v) => has (M.fields σ' o') σ' f v) &&
    (keys o σ).length == 2 && (keys o' σ').length == 2 &&
    ((keys o σ).zip (keys o' σ')).all fun (k, k') => M.keyIs k k' && isSameProperty (M.prop σ o k) (M.prop σ' o' k')

/-- Whether the realm's way to make a function and the operation give the same object. -/
def isCreated (Q : Machine.Program) (w : Where) (p : Place) (f : FunctionObject) : Bool :=
  match created Q w p f, Machine.Realm.newFunction { prog := Q, callers := [], context := [], agent := w.agent } w.realm w.proto true f w.store with
  | some (o, σ), (o', σ') => areAlike o σ o' σ'
  | none, _ => false

/-- The realm of ES2026 with Annex B, and the operations as the machine has them. -/
def program : Machine.Program := lower (parts Ecma.Gen.Es2026.AnnexB.program) KernelTest.parser

/-- The functions of this realm from the `40 * i`-th on, 40 of them. -/
def part (i : Nat) : List (Name × Place × FunctionObject) := ((functions Ecma.Gen.Es2026.AnnexB.program).drop (40 * i)).take 40

/-- Whether each of some functions is what the operation creates for it. -/
def areCreated (fs : List (Name × Place × FunctionObject)) : Bool :=
  let w := place program
  fs.all fun (_, p, f) => isCreated program w p f

end EcmaEngine.BuiltinFunctionTest

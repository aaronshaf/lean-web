import EcmaEngine.FunctionsTest
import EcmaEngine.KernelProgram

/-!
# Each built-in function is what CreateBuiltinFunction creates (§10.3.4)

"Each built-in function defined in this specification is created by calling the CreateBuiltinFunction abstract operation." A new realm makes the functions of its table in one step,
with `Machine.Realm.newFunction`. Here the kernel runs the operation itself, with the behaviour, the length and the name of a function of the table, and compares the two objects:
their slots and internal methods with the values, and their properties with the attributes and in their order.
-/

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

/-- The kernel checks 40 functions at a time and forgets them after that: all in one theorem would take 38 GB of memory. -/
local macro "forty" : tactic => `(tactic| decide +kernel)

theorem part0 : areCreated (part 0) = true := by forty
theorem part1 : areCreated (part 1) = true := by forty
theorem part2 : areCreated (part 2) = true := by forty
theorem part3 : areCreated (part 3) = true := by forty
theorem part4 : areCreated (part 4) = true := by forty
theorem part5 : areCreated (part 5) = true := by forty
theorem part6 : areCreated (part 6) = true := by forty
theorem part7 : areCreated (part 7) = true := by forty
theorem part8 : areCreated (part 8) = true := by forty
theorem part9 : areCreated (part 9) = true := by forty
theorem part10 : areCreated (part 10) = true := by forty
theorem part11 : areCreated (part 11) = true := by forty
theorem part12 : areCreated (part 12) = true := by forty
theorem part13 : areCreated (part 13) = true := by forty
theorem part14 : areCreated (part 14) = true := by forty

theorem of_parts (n : Nat) (fs : List (Name × Place × FunctionObject)) (h : ∀ i, i < n → areCreated ((fs.drop (40 * i)).take 40) = true) :
    areCreated (fs.take (40 * n)) = true := by
  induction n with
  | zero => simp [areCreated]
  | succ n ih =>
    have h₁ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h₂ := h n (Nat.lt_succ_self n)
    unfold areCreated at *
    rw [Nat.mul_succ, List.take_add, List.all_append, h₁, h₂]
    rfl

/-- spec 010 FR12 (§10.3.4): "Each built-in function defined in this specification is created by calling the CreateBuiltinFunction abstract operation": each of the 588 functions of the
realm of ES2026 with Annex B, those that are getters and setters too, is the object that the operation creates, and those of ES2026 without the annex are among them. The functions that steps
create all come from the operation itself (`UsesTest.uses_are_listed`). -/
theorem functions_are_created : areCreated (functions Ecma.Gen.Es2026.AnnexB.program) = true ∧ (functions Ecma.Gen.Es2026.AnnexB.program).length = 588 ∧
    (functions Ecma.Gen.Es2026.program).all (fun (x, p, f) => (functions Ecma.Gen.Es2026.AnnexB.program).any fun (x', p', f') =>
      Nat.beq f.alg f'.alg && Nat.beq x x' && p == p' && f == f') = true := by
  have hn : (functions Ecma.Gen.Es2026.AnnexB.program).length = 588 := by decide +kernel
  refine ⟨?_, hn, by decide +kernel⟩
  have h := of_parts 15 (functions Ecma.Gen.Es2026.AnnexB.program) fun i hi => by
    match i, hi with
    | 0, _ => exact part0
    | 1, _ => exact part1
    | 2, _ => exact part2
    | 3, _ => exact part3
    | 4, _ => exact part4
    | 5, _ => exact part5
    | 6, _ => exact part6
    | 7, _ => exact part7
    | 8, _ => exact part8
    | 9, _ => exact part9
    | 10, _ => exact part10
    | 11, _ => exact part11
    | 12, _ => exact part12
    | 13, _ => exact part13
    | 14, _ => exact part14
  rwa [List.take_of_length_le (by rw [hn]; decide)] at h

/-- spec 010 FR12, spec 005 FR13: a function with another length, another name, another algorithm or a [[Construct]] is another object. -/
theorem others_are_not :
    let f : FunctionObject := { alg := n%"F", length := 1, name := u%"f" }
    let Q := lower (parts { Ecma.Gen.Es2026.program with intrinsics := .leaf, globals := [.data (.string u%"f") (.function f) true false true] }) KernelTest.parser
    let w := place Q
    let made := created Q w (.value (.string u%"f")) f
    let isMade (f : FunctionObject) : Bool :=
      match made, Machine.Realm.newFunction { prog := Q, callers := [], context := [], agent := w.agent } w.realm w.proto true f w.store with
      | some (o, σ), (o', σ') => areAlike o σ o' σ'
      | none, _ => false
    isMade f = true ∧ [{ f with length := 2 }, { f with name := u%"g" }, { f with alg := n%"G" }, { f with constructor := true }, { f with async := true }].all
      (fun g => !isMade g) = true := by decide +kernel

end EcmaEngine.BuiltinFunctionTest

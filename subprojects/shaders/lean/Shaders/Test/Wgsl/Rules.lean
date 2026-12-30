import Shaders.Wgsl.Overload
import Shaders.Wgsl.Pure

/-!
# Tests of types and of the rules that apply

Without a module: the types stand here as they are, and an expression is its form with the types of its parts.
-/

namespace Shaders.Test.Wgsl.Rules

open Shaders.Wgsl

private abbrev bool : Ty := .scalar .bool
private abbrev int : Ty := .scalar .abstractInt
private abbrev float : Ty := .scalar .abstractFloat
private abbrev i32 : Ty := .scalar .i32
private abbrev u32 : Ty := .scalar .u32
private abbrev f32 : Ty := .scalar .f32
private abbrev f16 : Ty := .scalar .f16
private def vec (n : Nat) (s : Scalar) : Ty := .vec (.is n) (.is s)
private def mat (c r : Nat) (s : Scalar) : Ty := .mat (.is c) (.is r) (.is s)
private def array (n : Nat) (t : Ty) : Ty := .array t (some (.is n))
private def ref (t : Ty) (space : AddressSpace := .function) (mode : AccessMode := .read_write) : Ty := .ref (.is space) t (.is mode)
private def ptr (t : Ty) (space : AddressSpace := .function) (mode : AccessMode := .read_write) : Ty := .ptr (.is space) t (.is mode)
private def buffer (n : Nat) : Ty := .buffer (some (.is n))

/-- Types of every kind. -/
def family : List Ty :=
  let scalars : List Scalar := [.bool, .abstractInt, .abstractFloat, .i32, .u32, .f32, .f16]
  let floats : List Scalar := [.abstractFloat, .f32, .f16]
  let plain := scalars.map .scalar ++ scalars.map (vec 2) ++ scalars.map (vec 3) ++ floats.map (mat 2 3) ++ floats.map (mat 3 2)
  let arrays := [array 2 int, array 3 int, array 2 float, array 2 i32, array 2 f32, array 2 (vec 2 .abstractInt), array 2 (vec 2 .f16), array 2 (array 2 int), array 2 (array 2 f16),
    .array f32 none]
  let parts : List Ty := [.parts .modf none .abstractFloat, .parts .modf none .f32, .parts .frexp none .abstractFloat, .parts .frexp none .f16,
    .parts .modf (some (.is 2)) .abstractFloat, .parts .modf (some (.is 2)) .f16]
  plain ++ arrays ++ parts ++ [ref f32, ref (vec 3 .f32) .storage .read, ref (array 2 f32) .uniform .read, .struct "S", .atomic u32, .sampler,
    .swizzle (.is .function) (.is .f32) (.is 4) (.is 2), ptr f32, ptr (buffer 8) .storage .read, ptr (buffer 4) .storage .read, ptr (.buffer none) .storage .read]

/-- spec 067 FR1: the types that a type is converted to are those for which the table has a rank, with this rank. -/
def targets_are_those_with_a_rank : Bool :=
  family.all fun source =>
    let all := targets source
    (all.filter (·.rank = 0)).any (·.type = source) ∧
    -- A pointer to a buffer is converted where it is an argument, and the target is said there.
    all.all (fun t => conversionRank .other source t.type = some t.rank) ∧
    family.all fun target => (all.find? (·.type = target)).map (·.rank) = conversionRank .other source target

#guard targets_are_those_with_a_rank

/-- Some ranks of the table in §6.1.2, those of the last two lines only between an argument and its parameter. -/
def ranks : List (Ty × Ty × Option Nat) := [
    (float, f32, some 1), (float, f16, some 2), (int, i32, some 3), (int, u32, some 4), (int, float, some 5), (int, f32, some 6), (int, f16, some 7), (i32, u32, none),
    (f32, f16, none), (float, int, none), (int, bool, none), (vec 2 .abstractInt, vec 2 .f32, some 6), (vec 2 .abstractInt, vec 3 .f32, none), (vec 2 .i32, vec 2 .i32, some 0),
    (array 2 (array 2 int), array 2 (array 2 f16), some 7), (mat 2 3 .abstractFloat, mat 2 3 .f16, some 2), (ref f32, f32, some 0), (ref f32, ref f32, some 0),
    (.swizzle (.is .function) (.is .f32) (.is 4) (.is 2), vec 2 .f32, some 0), (ref (vec 2 .f32) .storage .write, vec 2 .f32, none),
    (ptr (buffer 8) .storage .read, ptr (buffer 4) .storage .read, some 1), (ptr (buffer 4) .storage .read, ptr (buffer 8) .storage .read, none),
    (ptr (buffer 8) .storage .read, ptr (.buffer none) .storage .read, some 1)
  ]

/-- spec 067 FR1: the ranks are those of the table. -/
def ranks_are_those_of_the_table : Bool := ranks.all fun (source, target, rank) => conversionRank .argument source target = rank

#guard ranks_are_those_of_the_table

/-- spec 067 FR1: §6.1.2: “Conversion to f32 is always preferred over f16”, and an abstract integer is an `i32`. -/
def concrete_types_are_preferred_as_said : Bool :=
  let Γ : Types := {}
  let concrete := concretization Γ
  concrete int = some i32 ∧ concrete float = some f32 ∧ concrete (vec 3 .abstractInt) = some (vec 3 .i32) ∧ concrete (array 2 (array 2 int)) = some (array 2 (array 2 i32)) ∧
  concrete u32 = some u32 ∧ concrete (ref u32) = some u32 ∧ concrete (.parts .modf none .abstractFloat) = some (.parts .modf none .f32)

#guard concrete_types_are_preferred_as_said

/-- spec 067 FR1: when a type of a rule fits a type, what its names stand for makes this type of it. -/
def fits_give_the_type_back : Bool :=
  let asked := expressionRules.flatMap fun rule =>
    rule.conclusions.map (·.2) ++ rule.premises.flatMap fun | .typed _ types | .oneOf _ types => types | _ => []
  let fits := asked.flatMap fun p => family.filterMap fun t => (Substitution.matchType [] p t).map fun σ => decide (σ.apply p = some t)
  fits.length > 1000 ∧ fits.all id

#guard fits_give_the_type_back

/-! ## Layouts (§14.4) -/

/-- spec 067 FR1: the rows of §14.4.1 for each matrix type say the same as the one for all of them, by the size of an array of columns. -/
def rows_for_matrices_agree : Bool :=
  let rows := Gen.layouts.filterMap fun row => match row.types, row.align, row.size with
    | ([.mat (.is c) (.is r) (.is s)], []), .bytes align, .bytes size => some (mat c r s, align, size)
    | _, _, _ => none
  rows.length = 18 ∧ rows.all fun (t, align, size) => ({} : Types).measure t = some (align, size)

#guard rows_for_matrices_agree

/-- spec 067 FR1: scalars, vectors, arrays, atomics and structures lie as §14.4.1 says, and an atomic of a vector as its vector. -/
def types_have_their_sizes : Bool :=
  let s := ({} : Types).declare "S" [{ name := "a", type := f32 }, { name := "b", type := vec 3 .f32 }, { name := "c", type := f16 }]
  let t := ({ structures := [s] } : Types).declare "T" [{ name := "a", type := .struct "S", size := some 64 }, { name := "b", type := u32, align := some 16 }, { name := "c", type := .array u32 none }]
  let Γ : Types := { structures := [t, s] }
  let sizes := [ (f16, 2, 2), (vec 3 .f32, 16, 12), (vec 3 .f16, 8, 6), (.atomic u32, 4, 4), (.atomic (vec 2 .u32), 8, 8), (array 2 (vec 3 .f32), 16, 32), (.struct "S", 16, 32),
    (array 3 (.struct "S"), 16, 96) ]
  sizes.all (fun (t, align, size) => Γ.measure t = some (align, size)) ∧ s.offsets = [0, 16, 28] ∧ t.offsets = [0, 64, 68] ∧ Γ.measure (.array f32 none) = none ∧
    leastSize Γ (.struct "T") = 72 ∧ Γ.obeysLayout .uniform false 4 (.struct "S") ∧
    -- “Disallowed if C is uniform except as the result of a buffer_view built-in function”
    Γ.obeysLayout .storage false 4 (.struct "T") ∧ !Γ.obeysLayout .uniform false 4 (.array (vec 4 .f32) none) ∧ !Γ.obeysLayout .uniform false 4 (.struct "T") ∧ Γ.obeysLayout .uniform true 4 (.array (vec 4 .f32) none)

#guard types_have_their_sizes

/-! ## Overload resolution (§6.1.3) -/

/-- What an expression is whose parts have these types; `isConst` says whether they are const-expressions. -/
def typeOf (phrase : (Ty → Fact) → Phrase) (isConst : Bool) (Γ : Types := {}) : Except Unresolved Ty :=
  let phrase := phrase fun t => { type := t, isConst }
  (resolve Γ phrase.facts (candidates Γ phrase)).map (·.result)

/-- What a built-in function gives for arguments of these types. -/
def callOf (name : String) (template : List TemplateArgument) (arguments : List Ty) (isConst : Bool) (Γ : Types := {}) : Except Unresolved Ty :=
  let facts := arguments.map fun type => { type, isConst }
  (resolve Γ facts ((functionCandidates Γ name template facts).map (·.1))).map (·.result)

/-- Two operands and what an operator gives for them: none if no rule applies. -/
def operators : List (String × Ty × Ty × Option Ty) := [
    ("+", int, int, some int), ("+", int, float, some float), ("+", int, i32, some i32), ("+", u32, int, some u32), ("*", int, f16, some f16), ("-", i32, u32, none),
    ("+", i32, float, none), ("+", bool, bool, none), ("+", vec 2 .f32, vec 2 .f32, some (vec 2 .f32)), ("+", vec 2 .f32, vec 3 .f32, none), ("*", vec 2 .f32, int, some (vec 2 .f32)),
    ("*", mat 2 3 .f32, vec 2 .f32, some (vec 3 .f32)), ("*", vec 3 .f32, mat 2 3 .f32, some (vec 2 .f32)), ("*", mat 2 3 .f32, vec 3 .f32, none),
    ("*", mat 2 3 .f32, mat 3 2 .f32, some (mat 3 3 .f32)), ("*", mat 2 3 .f16, float, some (mat 2 3 .f16)), ("+", mat 2 3 .f32, mat 2 3 .f32, some (mat 2 3 .f32)), ("/", mat 2 3 .f32, f32, none),
    ("<", int, float, some bool), ("<", vec 3 .i32, vec 3 .abstractInt, some (vec 3 .bool)), ("==", bool, bool, some bool), ("<", bool, bool, none), ("==", mat 2 3 .f32, mat 2 3 .f32, none),
    ("&&", bool, bool, some bool), ("&&", i32, bool, none), ("&", bool, bool, some bool), ("&", vec 2 .bool, vec 2 .bool, some (vec 2 .bool)), ("^", bool, bool, none), ("|", u32, int, some u32),
    ("<<", i32, u32, some i32), ("<<", i32, i32, none), ("<<", int, int, some int), ("<<", int, u32, some int), (">>", vec 2 .u32, vec 2 .abstractInt, some (vec 2 .u32)), ("<<", vec 2 .u32, u32, none),
    -- A value is read from memory where a rule asks for one.
    ("+", ref f32, float, some f32), ("+", ref f32 .storage .write, float, none), ("%", ref (vec 2 .i32), i32, some (vec 2 .i32))
  ]

/-- A function with a template list, the types of its arguments and that of its result. -/
def calls : List (String × List TemplateArgument × List Ty × Option Ty) := [
    ("max", [], [int, u32], some u32), ("max", [], [int, float], some float), ("max", [], [i32, u32], none), ("max", [], [vec 2 .f32, f32], none), ("abs", [], [vec 3 .i32], some (vec 3 .i32)),
    ("clamp", [], [f16, int, float], some f16), ("select", [], [int, f32, bool], some f32), ("select", [], [vec 2 .f32, vec 2 .f32, vec 2 .bool], some (vec 2 .f32)), ("dot", [], [vec 2 .i32, vec 2 .abstractInt], some i32),
    ("length", [], [vec 2 .abstractInt], some float), ("sqrt", [], [i32], none), ("modf", [], [float], some (.parts .modf none .abstractFloat)), ("frexp", [], [vec 2 .f16], some (.parts .frexp (some (.is 2)) .f16)),
    ("vec2", [], [int, float], some (vec 2 .abstractFloat)), ("vec3", [], [vec 2 .f32, int], some (vec 3 .f32)), ("vec2", [.type u32], [f32, f32], none), ("vec2", [.type u32], [vec 2 .f32], some (vec 2 .u32)),
    ("vec4", [], [vec 2 .f32, vec 3 .f32], none), ("mat2x2", [], [int, int, int, int], some (mat 2 2 .abstractFloat)), ("mat2x3", [], [vec 3 .f16, vec 3 .f16], some (mat 2 3 .f16)),
    ("array", [], [int, int, float], some (array 3 float)), ("array", [.type f32, .count (.is 2)], [int, int], some (array 2 f32)), ("array", [.type f32, .count (.is 2)], [int], none),
    ("f32", [], [int], some f32), ("bool", [], [f16], some bool), ("i32", [], [vec 2 .i32], none), ("bitcast", [.type (vec 2 .f16)], [u32], some (vec 2 .f16)), ("bitcast", [.type f32], [vec 2 .f16], some f32),
    ("bitcast", [.type (vec 2 .f32)], [f32], none), ("all", [], [vec 4 .bool], some bool), ("extractBits", [], [vec 2 .u32, int, u32], some (vec 2 .u32)), ("ldexp", [], [float, i32], some f32),
    ("transpose", [], [mat 2 3 .f32], some (mat 3 2 .f32)), ("determinant", [], [mat 2 3 .f32], none), ("unpack4x8snorm", [], [int], some (vec 4 .f32)), ("pack4xI8", [], [vec 4 .i32], some u32),
    ("atomicAdd", [], [ptr (.atomic u32) .storage, int], some u32), ("atomicAdd", [], [ptr (.atomic u32) .storage .read, int], none), ("atomicLoad", [], [ptr (.atomic i32) .workgroup], some i32),
    ("arrayLength", [], [ptr (.array f32 none) .storage .read], some u32), ("arrayLength", [], [ptr (array 2 f32) .storage .read], none), ("workgroupUniformLoad", [], [ptr f32 .workgroup], some f32),
    ("textureSample", [], [.texture (.sampled .d2 false (.is .f32)), .sampler, vec 2 .f32], some (vec 4 .f32)), ("textureSample", [], [.texture (.sampled .d2 false (.is .u32)), .sampler, vec 2 .f32], none),
    ("textureLoad", [], [.texture (.sampled .d2 true (.is .u32)), vec 2 .i32, u32, int], some (vec 4 .u32)), ("textureDimensions", [], [.texture (.depth .cube false)], some (vec 2 .u32)),
    ("textureStore", [], [.texture (.storage .d1 false (.is .r32uint) (.is .write)), int, vec 4 .abstractInt], some .allTypes), ("subgroupAdd", [], [vec 2 .f32], some (vec 2 .f32))
  ]

/-- spec 067 FR1: of the rules that apply, the one of §6.1.3 is taken: const-expressions are converted as little as they have to. -/
def overloads_are_resolved : Bool :=
  let Γ : Types := { features := { enabled := [.f16, .subgroups] } }
  operators.all (fun (op, a, b, result) => (typeOf (fun f => .binary op (f a) (f b)) true Γ).toOption = result) ∧
  calls.all fun (name, template, arguments, result) => (callOf name template arguments true Γ).toOption = result

#guard overloads_are_resolved

/-- spec 067 FR1: §6.1.3: “if any subexpression in the phrase is not a const-expression, then all subexpressions in the phrase must have a concrete type.” -/
def abstract_types_need_constants : Bool :=
  let shift (isConst : Bool) := resolve {} [⟨int, true⟩, ⟨u32, isConst⟩] (candidates {} (.binary "<<" ⟨int, true⟩ ⟨u32, isConst⟩)) |>.map (·.result) |>.toOption
  shift true = some int ∧ shift false = some i32

#guard abstract_types_need_constants

/-- Accesses to parts of a value: a type, what stands behind it, and the type of that. -/
def accesses : List (Ty × String × Option Ty) := [
    (vec 3 .f32, "x", some f32), (vec 3 .f32, "b", some f32), (vec 2 .f32, "z", none), (vec 2 .i32, "yxxy", some (vec 4 .i32)), (vec 2 .f32, "xr", none), (vec 2 .f32, "xyxyx", none),
    -- §8.6: a swizzle view is of a reference “with read_write access mode”, and one that can only be read is read.
    (ref (vec 3 .f32), "y", some (ref f32)), (ref (vec 3 .f32) .storage .read_write, "zx", some (.swizzle (.is .storage) (.is .f32) (.is 3) (.is 2))),
    (ref (vec 3 .f32) .storage .read, "zx", some (vec 2 .f32)),
    (.parts .frexp none .f32, "exp", some i32), (.parts .frexp (some (.is 3)) .abstractFloat, "exp", some (vec 3 .abstractInt)), (.parts .modf none .f32, "whole", some f32), (.exchanged u32, "exchanged", some bool),
    (.struct "S", "a", some f32), (.struct "S", "b", none), (ref (.struct "S") .uniform .read, "a", some (ref f32 .uniform .read)), (f32, "x", none)
  ]

/-- spec 067 FR1: members, components and swizzles have the types that §8.5 gives them, as values and as references. -/
def parts_have_their_types : Bool :=
  let Γ : Types := {}
  let Γ : Types := { structures := [Γ.declare "S" [{ name := "a", type := f32 }]] }
  accesses.all (fun (t, name, result) => (typeOf (fun f => .dot (f t) name) true Γ).toOption = result) ∧
  (typeOf (fun f => .index (f (mat 2 3 .f32)) (f int)) true Γ).toOption = some (vec 3 .f32) ∧ (typeOf (fun f => .index (f (ref (array 2 u32))) (f u32)) false Γ).toOption = some (ref u32) ∧
  (typeOf (fun f => .index (f (array 2 u32)) (f float)) true Γ).toOption = none ∧ (typeOf (fun f => .unary "&" (f (ref u32 .storage .read))) false Γ).toOption = some (ptr u32 .storage .read) ∧
  (typeOf (fun f => .unary "*" (f (ptr u32 .workgroup))) false Γ).toOption = some (ref u32 .workgroup) ∧ (typeOf (fun f => .unary "-" (f u32)) true Γ).toOption = none

#guard parts_have_their_types

/-! ## Operands that are refused -/

private def ints (s : Scalar) (all : List Int) : Option Value := some (match all with
  | [n] => .scalar s (.ofInt n)
  | all => .vec s (all.map .ofInt))

/-- Operands of which the values in the list are known, and what is said of them. -/
def operands : List (Scalar × String × List (Option Value) × Option Fault) := [
    (.i32, "/", [none, ints .i32 [0]], some .divisionByZero), (.u32, "%", [none, ints .u32 [1, 0]], some .divisionByZero), (.i32, "/", [ints .i32 [-2147483648], ints .i32 [-1]], some .quotientOverflow),
    (.i32, "/", [none, ints .i32 [-1]], none), (.f32, "/", [none, some (.scalar .f32 (.ofFloat 0))], none), (.u32, "<<", [none, ints .u32 [32]], some .shiftTooFar), (.u32, ">>", [none, ints .u32 [31]], none),
    (.i32, "<<", [ints .i32 [1], ints .u32 [31]], some .shiftOverflow), (.u32, "<<", [ints .u32 [1], ints .u32 [31]], none), (.u32, "<<", [ints .u32 [3], ints .u32 [31]], some .shiftOverflow),
    (.i32, "clamp", [none, ints .i32 [3], ints .i32 [2]], some (.argumentsOf "clamp")), (.i32, "clamp", [none, ints .i32 [3], none], none), (.u32, "extractBits", [none, ints .u32 [30], ints .u32 [3]], some (.argumentsOf "extractBits")),
    (.f32, "ldexp", [none, ints .i32 [129]], some (.argumentsOf "ldexp")), (.f16, "ldexp", [none, ints .i32 [16]], none), (.f16, "ldexp", [none, ints .i32 [17]], some (.argumentsOf "ldexp")),
    (.f32, "smoothstep", [some (.scalar .f32 (.ofFloat 1)), some (.scalar .f32 (.ofFloat 1)), none], some (.argumentsOf "smoothstep")), (.f32, "quadBroadcast", [none, ints .u32 [4]], some (.argumentsOf "quadBroadcast"))
  ]

/-- spec 067 FR1: an operand that is known too early to be refused by the shader is refused before it runs. -/
def known_operands_are_refused : Bool := operands.all fun (s, name, known, fault) => refuse s name known = fault

#guard known_operands_are_refused

end Shaders.Test.Wgsl.Rules

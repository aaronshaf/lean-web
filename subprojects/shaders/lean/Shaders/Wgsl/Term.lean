import Shaders.Wgsl.Class
import Shaders.Wgsl.Function
import Shaders.Wgsl.Module
import Shaders.Wgsl.Table
import Shaders.Wgsl.Value

/-!
# A module whose names and types are known

What type checking makes of a module: every name is what it stands for, every value that is read from memory or converted says so, `for` and `while`
are the loops that the text says they stand for (WGSL §9.4.4, §9.4.5), and an expression that a module's author could have worked out is its
value.
-/

namespace Shaders.Wgsl

/-- A variable of the module by its name, or one of a function by its number. -/
inductive VariableId where
  | global (name : String)
  | «local» (number : Nat)
deriving DecidableEq, Repr

/-- What stands in a template list: a type, a number, or the name of an access mode, an address space or a texel format (§3.9, §6.4). -/
inductive TemplateArgument where
  | type (is : Ty)
  | count (is : Slot Nat)
  | enumerant (is : Enumerant)
deriving DecidableEq, Repr

/-- What is called. -/
inductive Callee where
  /-- A built-in function (§17), with its template list. -/
  | builtin (name : String) (template : List TemplateArgument)
  /-- The constructor of a structure (§17.1.2.15). -/
  | struct (name : String)
  /-- The constructor of the zero value of a type (§17.1.1). -/
  | zero (type : Ty)
  | function (name : String)
deriving DecidableEq, Repr

/-- Where a function is called, with the places of its arguments, and what the filters around that place make of its diagnostics (§2.3.3). -/
structure Site where
  place : Place
  filters : List (TriggeringRule × Severity)
  arguments : List Place := []
deriving Repr, Inhabited

/-- An expression whose type is known. A reference and a pointer to the same memory are the same value here. -/
inductive Term where
  | constant (type : Ty) (is : Value)
  /-- A pipeline-overridable constant (§7.2.2). -/
  | override (name : String) (type : Ty)
  /-- A variable, which is a reference to its memory. -/
  | variable (is : VariableId) (type : Ty)
  /-- What a `let` declares, or a formal parameter. -/
  | value (number : Nat) (type : Ty)
  /-- §6.5.8, the Load Rule: “a read access is performed to produce the result value.” -/
  | load (of : Term) (type : Ty)
  /-- A feasible automatic conversion (§6.1.2). -/
  | convert (of : Term) (type : Ty)
  | unary (operator : String) (of : Term) (type : Ty)
  | binary (operator : String) (left right : Term) (type : Ty)
  /-- A component of a vector, or a reference to it. -/
  | component (of : Term) (index : Nat) (type : Ty)
  /-- Some components of a vector, or a swizzle view of them (§8.6). -/
  | swizzle (of : Term) (indices : List Nat) (type : Ty)
  | member (of : Term) (name : String) (type : Ty)
  | index (of index : Term) (type : Ty)
  | address (of : Term) (type : Ty)
  | content (of : Term) (type : Ty)
  /-- A call. There is no type if the function returns nothing. -/
  | call (site : Site) (callee : Callee) (arguments : List Term) (type : Option Ty)
deriving Repr

instance : Inhabited Term := ⟨.constant (.scalar .bool) (.scalar .bool (.ofBool false))⟩

mutual
/-- A statement. -/
inductive Command where
  /-- `var x = e;` -/
  | declare (number : Nat) (store : Ty) (initializer : Option Term)
  /-- `let x = e;` -/
  | bind (number : Nat) (value : Term)
  /-- `x = e;`, where the left side is a reference or a swizzle view. -/
  | assign (left right : Term)
  /-- `x += e;`, with the type of the sum. -/
  | update (left : Term) (operator : String) (right : Term) (type : Ty)
  /-- `_ = e;` -/
  | phony (value : Term)
  /-- `f(e);` -/
  | call (is : Term)
  | «if» (condition : Term) (yes no : List Command)
  | switch (selector : Term) (cases : List Case)
  /-- A loop with its `continuing`, and the condition of the `break if` at the end of it. -/
  | loop (body continuing : List Command) (breakIf : Option Term)
  | block (body : List Command)
  | «break»
  | «continue»
  | «return» (value : Option Term)
  | discard

/-- A clause of a `switch`, with the values of its selectors: `none` is `default`. -/
inductive Case where
  | mk (selectors : List (Option Int)) (body : List Command)
end

instance : Inhabited Command := ⟨.discard⟩

structure Parameter where
  number : Nat
  name : String
  type : Ty
  io : IoAttributes
deriving Repr, Inhabited

/-- A user-defined function (§11.1). -/
structure Routine where
  name : String
  place : Place
  parameters : List Parameter
  returns : Option Ty
  returnIo : IoAttributes
  body : List Command
  /-- How many numbers its parameters, values and variables have. -/
  count : Nat
  /-- Its return value has to be used (§12.12). -/
  mustUse : Bool
  /-- An entry point has a stage (§13.2). -/
  stage : Option Stage
  /-- The x, y, and z dimensions of the workgroup grid (§12.15). -/
  workgroupSize : List Term
  subgroupSize : Option Term

/-- A variable at module scope (§7.3). -/
structure GlobalVariable where
  name : String
  space : AddressSpace
  store : Ty
  access : AccessMode
  /-- Its group and its binding (§13.3.2). -/
  binding : Option (Nat × Nat)
  initializer : Option Term
deriving Repr

/-- An override-declaration (§7.2.2). -/
structure OverrideDeclaration where
  name : String
  id : Option Nat
  type : Ty
  initializer : Option Term
deriving Repr

/-- A module that is checked. -/
structure Program where
  types : Types
  /-- The element counts that are only known when the pipeline is created, by what stands for them in a type. -/
  counts : List (String × Term)
  overrides : List OverrideDeclaration
  variables : List GlobalVariable
  functions : List Routine
  /-- Where a value was decided by a choice that the text leaves to the implementation. -/
  unsure : List Place

/-- The type of an expression; of a call that returns nothing there is none. -/
def Term.type? : Term → Option Ty
  | .constant t _ | .override _ t | .variable _ t | .value _ t | .load _ t | .convert _ t | .unary _ _ t | .binary _ _ _ t | .component _ _ t
  | .swizzle _ _ t | .member _ _ t | .index _ _ t | .address _ t | .content _ t => some t
  | .call _ _ _ t => t

/-- How many parts a type has that an index can ask for, if that is known. “N is the number of components of the vector type”, “N is the number of
columns of the matrix type”, “N is the element count of the fixed-size array type”. -/
def Ty.partCount? : Ty → Option Nat
  | .vec (.is n) _ | .mat (.is n) _ _ | .array _ (some (.is n)) => some n
  | .ref _ store _ | .ptr _ store _ => store.partCount?
  | .swizzle _ _ _ (.is kept) => some kept
  | _ => none

end Shaders.Wgsl

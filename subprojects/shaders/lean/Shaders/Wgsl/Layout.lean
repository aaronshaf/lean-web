import Shaders.Wgsl.Class
import Shaders.Wgsl.Gen.Modules

/-!
# How values lie in memory

`AlignOf`, `SizeOf` and `StrideOf` of a type, and `OffsetOfMember` in a structure (WGSL §14.4), by the table of §14.4.1. The table says of some
types what they are by those of others, so what is here goes through the parts of a type.
-/

namespace Shaders.Wgsl

/-- The least multiple of a number that is not less than another one: §14.4, `roundUp(k, n)`. -/
def roundUp (k n : Nat) : Nat := if k = 0 then n else (n + k - 1) / k * k

namespace Types

/-- The row of a table for a type, with what its names stand for. -/
def rowFor {α : Type} (Γ : Types) (rows : List α) (types : α → List Ty × List Premise) (t : Ty) : Option (α × Substitution) :=
  rows.findSome? fun row =>
    let (patterns, premises) := types row
    patterns.findSome? fun pattern => do
      let σ ← Substitution.matchType [] pattern t
      -- The premises of these tables say of a name which types it stands for, or that it is a structure.
      if premises.all fun premise => match premise with
        | .oneOf name all => all.any fun p => (σ.type? name).any fun t => (Substitution.matchType [] p t).isSome
        | .is name classes => (σ.type? name).any fun t => classes.any (·.all (Γ.isIn t))
        | _ => false
      then some (row, σ) else none

/-- What a table says of a number of bytes. `measure` gives the alignment and the size of another type. -/
def bytes (Γ : Types) (measure : Ty → Option (Nat × Nat)) (σ : Substitution) : Bytes → Option Nat
  | .bytes n => some n
  | .count name => match σ.count? (.param name) with
    | some (.is n) => some n
    | _ => none
  | .alignOf t => (σ.apply t).bind fun t => (measure t).map (·.1)
  | .sizeOf t => (σ.apply t).bind fun t => (measure t).map (·.2)
  | .roundUp to of => do return Wgsl.roundUp (← Γ.bytes measure σ to) (← Γ.bytes measure σ of)
  | .times n of => do return (← Γ.bytes measure σ n) * (← Γ.bytes measure σ of)
  | .greatestAlignOfMembers name | .pastLastMember name => match σ.type? name with
    -- What a structure has is worked out when it is declared.
    | some (.struct _) => none
    | _ => none
  -- The number of elements, and the size of a buffer, are only known when the shader runs.
  | .runtimeCount | .attachedBuffer | .notApplicable => none

/-- §14.4.1: the alignment and the size of a type, by the table. A type inside of another one is one step further on, and `fuel` is more than there
are steps. -/
def measureWith (Γ : Types) : (fuel : Nat) → Ty → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, t => match t with
    | .struct name => (Γ.structure? name).bind (·.layout)
    -- Reading (`docs/spec-issues/wgsl-slips.md`): the row for `atomic<T>` is for `u32` and `i32`, and this one is as its vector is, for §14.4.4 says
    -- that an atomic “has the same internal layout as a value of the underlying type T.”
    | .atomic (.vec n s) => Γ.measureWith fuel (.vec n s)
    | t => do
      let (row, σ) ← Γ.rowFor Gen.layouts (·.types) t
      return (← Γ.bytes (Γ.measureWith fuel) σ row.align, ← Γ.bytes (Γ.measureWith fuel) σ row.size)

/-- `AlignOf` and `SizeOf` of a type, if both are known when the module is compiled. -/
def measure (Γ : Types) (t : Ty) : Option (Nat × Nat) := Γ.measureWith (2 * (Γ.traits t).depth + 4) t

/-- `SizeOf` alone, which a buffer has too: “Except for buffer types, each host-shareable or fixed footprint type has an alignment.” The size of `buffer<N>` is N. -/
def sizeOf (Γ : Types) (t : Ty) : Option Nat := match t with
  | .buffer (some (.is n)) => some n
  | t => (Γ.measure t).map (·.2)

/-- `AlignOf` alone, which an array has too whose size is not known. -/
def alignOf (Γ : Types) : Ty → Option Nat
  | .array of _ => Γ.alignOf of
  | t => (Γ.measure t).map (·.1)

/-- §14.4: “It equals the size of the array’s element type, rounded up to the alignment of the element type: StrideOf(array<E, N>) =
roundUp(AlignOf(E), SizeOf(E))”. -/
def strideOf (Γ : Types) (element : Ty) : Option Nat := (Γ.measure element).map fun (align, size) => roundUp align size

/-- What the table of `RequiredAlignOf` (§14.4.5) has for a type in an address space: the bytes, and where the type can be. -/
private def requirement (Γ : Types) (space : AddressSpace) (t : Ty) : Option (Substitution × Bytes × InVariables) := do
  let (row, σ) ← Γ.rowFor Gen.requiredAligns (·.types) t
  let isStandard : Bool := space ≠ .uniform ∨ Γ.features.supported.contains .uniform_buffer_standard_layout
  return (("S", .type t) :: σ, if isStandard then row.standard else row.uniform)

/-- The alignment that a type needs in an address space (§14.4.5). -/
def requiredAlign (Γ : Types) (space : AddressSpace) (t : Ty) : Option Nat := do
  let (σ, bytes, _) ← Γ.requirement space t
  Γ.bytes (fun t => (Γ.alignOf t).map (·, 0)) σ bytes

/-- “Disallowed if C is uniform except as the result of a buffer_view built-in function”: whether a variable in an address space can have a type at all. -/
def isInVariables (Γ : Types) (space : AddressSpace) (t : Ty) : Bool := match Γ.requirement space t with
  | some (_, _, .never) => false
  | some (_, _, .unlessUniform) => space ≠ .uniform
  | _ => true

/-- §14.4.5: “All structure and array types directly or indirectly referenced by a variable must obey the constraints of the variable’s address
space.” `isView` says that it is the result of `bufferView`, and `fuel` is more than the depth of the type. -/
def obeysLayout (Γ : Types) (space : AddressSpace) (isView : Bool := false) : (fuel : Nat) → Ty → Bool
  | 0, _ => false
  | fuel + 1, t =>
    let isStandard : Bool := space ≠ .uniform ∨ Γ.features.supported.contains .uniform_buffer_standard_layout
    (isView || Γ.isInVariables space t) && match t with
    -- “Arrays of element type T must have an element stride that is a multiple of the RequiredAlignOf(T, C) for the address space C”, and “When
    -- uniform_buffer_standard_layout is not supported, the uniform address space requires that: Array elements are aligned to 16 byte
    -- boundaries.”
    | .array of _ => match Γ.strideOf of, Γ.requiredAlign space of with
      | some stride, some align => stride % align = 0 ∧ (isStandard ∨ stride % 16 = 0) ∧ Γ.obeysLayout space isView fuel of
      | _, _ => false
    | .struct name => match Γ.structure? name with
      | none => false
      | some s =>
        let members := s.members.zip s.offsets
        -- “Structure members of type T must have a byte offset from the start of the structure that is a multiple of the RequiredAlignOf(T, C) for
        -- the address space C”.
        members.all (fun (m, offset) => Γ.obeysLayout space isView fuel m.type && (Γ.requiredAlign space m.type).any (offset % · = 0)) &&
        -- “If a structure member itself has a structure type S, then the number of bytes between the start of that member and the start of any
        -- following member must be at least roundUp(16, SizeOf(S)).”
        (isStandard || (members.zip members.tail).all fun ((m, offset), (_, next)) => match m.type with
          | .struct _ => match Γ.measure m.type with
            | some (_, size) => next - offset ≥ roundUp 16 size
            | none => false
          | _ => true)
    | _ => true

/-- §14.4.2: the offsets of the members of a structure, and the first byte behind the last one, from the alignment and the size of each. “Each
subsequent member is placed at the lowest offset that satisfies the member type alignment, and which avoids overlap with the previous
member.” “OffsetOfMember(S, i) = roundUp(AlignOfMember(S, i ), OffsetOfMember(S, i-1) + SizeOfMember(S, i-1))” -/
def offsets : (start : Nat) → List (Nat × Nat) → List Nat × Nat
  | start, [] => ([], start)
  | start, (align, size) :: rest =>
    let offset := roundUp align start
    let (more, stop) := offsets (offset + size) rest
    (offset :: more, stop)

/-- The alignment and the size of a member. §14.4.2: “SizeOfMember(S, i) is k if the i’th member of S has attribute size(k). Otherwise, it is
SizeOf(T) where T is the type of the member. AlignOfMember(S, i) is k if the i’th member of S has attribute align(k). Otherwise, it is
AlignOf(T) where T is the type of the member.” An array whose size is not known has 0 here: it is the last member. -/
def measureMember (Γ : Types) (m : Member) : Option (Nat × Nat) := do
  let align ← Γ.alignOf m.type
  let size := (Γ.measure m.type).map (·.2)
  let size ← match m.type with
    | .array _ none => some (size.getD 0)
    | _ => size
  return (m.align.getD align, m.size.getD size)

/-- Declare a structure with these members: its traits, and its layout if all of its members have one. -/
def declare (Γ : Types) (name : String) (members : List Member) : Structure :=
  let traits := ofMembers (members.map fun m => Γ.traits m.type)
  match members.mapM Γ.measureMember with
  | none => { name, members, traits, layout := none, offsets := [] }
  | some all =>
    let (offsets, stop) := offsets 0 all
    -- §14.4.1: “max(AlignOfMember(S,1), ... , AlignOfMember(S,N))”, and “roundUp(AlignOf(S), justPastLastMember)”.
    let align := (all.map (·.1)).foldl max 1
    { name, members, traits, layout := some (align, roundUp align stop), offsets }

end Types

/-- `ArrayOffset(T)` and the elements of the array at the end of a type (§17.14). -/
def arrayAtEnd (Γ : Types) : Ty → Option (Nat × Ty)
  | .array of none => some (0, of)
  | .struct name => do
    let s ← Γ.structure? name
    match s.members.getLast?, s.offsets.getLast? with
    | some { type := .array of none, .. }, some offset => some (offset, of)
    | _, _ => none
  | _ => none

/-- “Define MinTypeSize(T) as: SizeOf(T), if T has a fixed footprint; StrideOf(T), if T is a runtime-sized array; ArrayOffset(T) + StrideOf(array<E>) if T is a
structure whose last member is a runtime-sized array”. -/
def leastSize (Γ : Types) (t : Ty) : Nat := match arrayAtEnd Γ t with
  | some (offset, of) => offset + (Γ.strideOf of).getD 0
  | none => ((Γ.measure t).map (·.2)).getD 0

end Shaders.Wgsl

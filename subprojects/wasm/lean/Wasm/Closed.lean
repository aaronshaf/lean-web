import Wasm.Gen.SyntaxTypes

/-!
# Closed types

"A type of any form is *closed* when it does not contain a heap type that is a type index or a recursive type index without a surrounding recursive type, i.e., all type indices have been substituted with
their defined type and all free recursive type indices have been unrolled." (`valid/conventions.rst`; spec 016 FR1)
-/

namespace Wasm

mutual
/-- `inside` says whether a recursive type is around it, which its recursive type indices are of. -/
def TypeUse.ClosedIn (inside : Bool) : TypeUse → Prop
  | .IDX _ => False
  | .REC _ => inside = true
  | .DEF t _ => t.Closed
def HeapType.ClosedIn (inside : Bool) : HeapType → Prop
  | .IDX _ => False
  | .REC _ => inside = true
  | .DEF t _ => t.Closed
  | _ => True
def ValType.ClosedIn (inside : Bool) : ValType → Prop
  | .REF _ t => t.ClosedIn inside
  | _ => True
def StorageType.ClosedIn (inside : Bool) : StorageType → Prop
  | .REF _ t => t.ClosedIn inside
  | _ => True
def FieldType.ClosedIn (inside : Bool) : FieldType → Prop
  | .mk _ t => t.ClosedIn inside
def CompType.ClosedIn (inside : Bool) : CompType → Prop
  | .STRUCT ts => fieldsClosed inside ts
  | .ARRAY t => t.ClosedIn inside
  | .FUNC ts us => valuesClosed inside ts ∧ valuesClosed inside us
def SubType.ClosedIn (inside : Bool) : SubType → Prop
  | .SUB _ us t => usesClosed inside us ∧ t.ClosedIn inside
/-- What is in a recursive type has it around itself. -/
def RecType.Closed : RecType → Prop
  | .REC ts => subtypesClosed ts
def fieldsClosed (inside : Bool) : List FieldType → Prop
  | [] => True
  | t :: ts => t.ClosedIn inside ∧ fieldsClosed inside ts
def valuesClosed (inside : Bool) : List ValType → Prop
  | [] => True
  | t :: ts => t.ClosedIn inside ∧ valuesClosed inside ts
def usesClosed (inside : Bool) : List TypeUse → Prop
  | [] => True
  | t :: ts => t.ClosedIn inside ∧ usesClosed inside ts
def subtypesClosed : List SubType → Prop
  | [] => True
  | t :: ts => t.ClosedIn true ∧ subtypesClosed ts
end

/-- A closed value type. -/
def ValType.Closed (t : ValType) : Prop := t.ClosedIn false

def DefType.Closed (t : DefType) : Prop := t.rectype.Closed

/-- spec 016 FR1: a type index makes a type open, and a recursive one does only outside of its recursive type. -/
theorem indices_are_open (x : TypeIdx) (n : Nat) :
    ¬(ValType.REF none (.IDX x)).Closed ∧ ¬(ValType.REF none (.REC n)).Closed ∧ (RecType.REC [.SUB none [] (.STRUCT [.mk none (.REF none (.REC n))])]).Closed := by
  simp [ValType.Closed, ValType.ClosedIn, HeapType.ClosedIn, RecType.Closed, subtypesClosed, SubType.ClosedIn, usesClosed, CompType.ClosedIn, fieldsClosed, FieldType.ClosedIn, StorageType.ClosedIn]

end Wasm

import EcmaEngine.RealmEntriesTest
import Intl.Gen.Next.Later.Program

/-!
# The objects of ECMA-402 in a new realm

What `EcmaEngine.RealmTest` says of the objects of ES2026, for those that ECMA-402 adds (its clauses 8 to 19). The kernel makes a realm of the program with all later texts and looks at each of them.
-/

namespace Intl.RealmTest

open Ecma Ecma.Notation EcmaEngine EcmaEngine.RealmTest

/-- The program with ECMA-402. -/
def program : Program := Ecma.Gen.Es2026.AnnexB.Next.Later.Intl.program

/-- The entries of the object `Intl` and of all whose names begin with it. -/
def ours : List Intrinsic := (entriesOf program).filter fun i => Name.bytes i.id |>.take 4 |>.beq [0x49, 0x6E, 0x74, 0x6C]

/-- spec 017 FR9, spec 010 FR5 (ECMA-402 §8, §10 to §19): the objects of ECMA-402 are what their entries say: their kind, their internal slots, what they inherit from, and their
properties with the values and attributes. Beside `Intl` they are ten constructors, their prototypes, and the two prototypes of what a Segmenter gives. -/
theorem objects_are_their_entries :
    ours.length = 23 ∧ (ours.filter isConstructor).length = 10 ∧ inRealm (model .v8) program (fun R => isAs R ours) = true := by decide +kernel

/-- An entry with other slots. -/
def withSlots (i : Intrinsic) (slots : List (Name × SlotValue)) : Intrinsic := { i with slots }

/-- spec 017 FR9, spec 005 FR13: the comparison refuses a List without its last item, a Record with another value, the name of another slot, and a Symbol with another description. -/
theorem other_slots_are_refused :
    let find (x : Name) : List Intrinsic := ours.filter fun i => Nat.beq i.id x
    let change (f : List (Name × SlotValue) → List (Name × SlotValue)) (x : Name) : Bool :=
      inRealm (model .v8) program fun R => isAs R (find x) && !isAs R ((find x).map fun i => withSlots i (f i.slots))
    let isOther (from_ to : SlotValue → Option SlotValue) : List (Name × SlotValue) → List (Name × SlotValue) := List.map fun (n, v) =>
      (n, ((from_ v).bind to).getD v)
    let list : SlotValue → Option SlotValue := fun | .list (v :: more) => some (.list (v :: more).dropLast) | _ => none
    let asked : SlotValue → Option SlotValue := fun | .implementation _ => some (.implementation n%"%Intl.Segmenter%.[[Other]]") | _ => none
    let symbol : SlotValue → Option SlotValue := fun | .newSymbol _ => some (.newSymbol u%"Other") | _ => none
    let table : SlotValue → Option SlotValue := fun | .list (.record fs _ :: more) => some (.list (.record fs [] :: more)) | _ => none
    change (isOther some list) n%"Intl.NumberFormat" = true ∧ change (isOther some asked) n%"Intl.Segmenter" = true ∧ change (isOther some symbol) n%"Intl" = true ∧
      change (isOther some table) n%"Intl.DateTimeFormat" = true := by
  decide +kernel

end Intl.RealmTest

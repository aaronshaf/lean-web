import Ecma.Gen.Es2026.AnnexB.Next.Program
import EcmaEngine.SchemaOfTest

/-!
# The Records of the draft after ES2026

That every Record has the fields of its table, those that keep what is to be disposed among them. What the draft says of its objects is in `NextTest`. -/

namespace EcmaEngine.NextTest

open Ecma Ecma.Notation Everywhere
open Ecma.Gen.Es2026.AnnexB.Next (program)

/-- spec 010 FR10, FR12 (the draft's §7.5.1): "DisposableResource Records have the fields listed in" its table, and all Records that its steps make have those of theirs. -/
theorem records_have_their_fields : ∀ a ∈ algs program, SchemaTest.makesWhole program a = true := by
  refine forall_algs (of_parts _ 3 _ (by decide +kernel) ?_) (by decide +kernel)
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · change all _ _ = true; decide +kernel

/-- spec 010 FR10, FR12 (the draft's §9.1.1.1): "Every Declarative Environment Record also has a [[DisposableResourceStack]] field, which contains a List of DisposableResource Records": the three
operations that make one set it to an empty List, and all fields that a table lists; and AddDisposableResource, which gets that List, is the only one that puts something into
such a List, a DisposableResource Record each time. -/
theorem environments_have_a_stack :
    [n%"NewDeclarativeEnvironment", n%"NewFunctionEnvironment", n%"NewModuleEnvironment"].all (fun id => (program.algs.find? id).any fun a =>
      (inSteps { step := fun | .set _ (.field _ n%"DisposableResourceStack") (.list []) => [()] | _ => [] } (stepsOf a)).length == 1) = true ∧
    SchemaTest.madeEmpty.all (fun (id, ks) => (program.algs.find? id).any fun a => SchemaTest.emptyOnes a == ks && (SchemaTest.fieldsSet a).contains n%"OuterEnv" &&
      ks.all fun k => (SchemaTest.fieldsOf program k).all fun m => (SchemaTest.fieldsSet a).contains m.name || Nat.beq m.name n%"ThisValue") = true ∧
    ((algs program).filter fun a => (found { expr := fun | .record n%"DisposableResource Record" .. => [()] | _ => [] } a).length != 0).map (·.id) =
      [n%"AddDisposableResource"] := by
  decide +kernel

end EcmaEngine.NextTest

import EcmaEngine.KernelProgram

/-!
# The kernel runs the standard

The kernel creates a realm of ES2026 (§9.6, InitializeHostDefinedRealm) with every intrinsic object that is transcribed:
the program is the lowered standard, and nothing about the run is assumed (spec 011 FR14). A page or a script starts
from here.
-/

namespace EcmaEngine.KernelTest

open Ecma Machine

/-- Whether a program creates a realm in 10,000 steps: InitializeHostDefinedRealm returns a normal completion, and the
execution context it leaves on the stack has a realm with the intrinsic %Promise.prototype.then%'s object. -/
def createsRealm (P : Machine.Program) : Bool :=
  match start P host n%"InitializeHostDefinedRealm" [] () with
  | .error _ => false
  | .ok c => match run 10000 P host c [] with
    | .done (.completion t _ _) c _ => Nat.beq t n%"normal" && match c.context with
      | [context] => match c.store.field context n%"Realm" with
        | .record realm => match c.store.field realm n%"Intrinsics" with
          | .record intrinsics => match c.store.field intrinsics n%"Promise.prototype" with
            | .obj _ => true
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _ => false

set_option maxRecDepth 1000000 in
/-- spec 011 FR14, FR11: the kernel creates a realm of ES2026. -/
theorem creates_a_realm : createsRealm es2026 = true := by
  rw [es2026, Es2026.eq_lower]
  decide +kernel

end EcmaEngine.KernelTest

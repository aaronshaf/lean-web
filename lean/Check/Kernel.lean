import Check.Pieces
import Check.Tactic.KernelCopy

/-!
# The machine for the kernel

Copies of the machine's functions that the kernel evaluates in fewer steps (`kernel_copy`), for the model with V8's profile.
Hardly any of them asks which host the machine runs with, so they are made here once, without a host. A module that follows
runs with a host imports this one, and its own `kernel_copy` adds the few that call the host's operations.
-/

namespace Check.Kernel

open Ecma EcmaEngine

/-- A host without operations. -/
def noHost : HostOps (model .v8) where
  State := Unit
  Choice := Unit
  op := fun alg _ _ _ _ => .stop (.unsupported alg)

set_option maxRecDepth 100000

-- What V8 computes with floating-point numbers stays as it is, and so does the start of a month: a copy of either takes gigabytes,
-- and few programs call them.
kernel_copy machine := Pieces.steps (p := .v8) (H := noHost) without V8.Fdlibm.mathFunction, V8.power,
  Machine.Prim.monthStart

end Check.Kernel

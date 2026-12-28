import Ecma.Machine.Run
import Ecma.Meta.Reducible
import EcmaEngine.Model

/-!
# What the kernel can compute with

spec 011 FR14: the kernel can run the machine with the exact model. Nothing on the way is defined by well-founded recursion, or
uses the hardware's numbers.
-/

namespace EcmaEngine.ReducibleTest

kernel_reducible Ecma.Machine.run, EcmaEngine.model

/-- A function by well-founded recursion. -/
def halvings (n : Nat) : Nat := if n ≤ 1 then 0 else halvings (n / 2) + 1
termination_by n

def twice (n : Nat) : Nat := halvings n + halvings n

/--
error: the kernel does not compute with WellFounded.Nat.fix, which EcmaEngine.ReducibleTest.twice needs: [WellFounded.Nat.fix,
 EcmaEngine.ReducibleTest.halvings,
 EcmaEngine.ReducibleTest.twice]
-/
#guard_msgs in
kernel_reducible twice

end EcmaEngine.ReducibleTest

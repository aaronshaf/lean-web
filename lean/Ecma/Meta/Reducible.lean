import Lean.Elab.Command

/-!
# The `kernel_reducible` command

`kernel_reducible f, g` fails unless the kernel can compute with `f` and `g`: with everything that they compute with, down to
Lean's own library, and without looking at proofs (spec 011 FR14). A definition by well-founded recursion does not unfold, and
nothing else says so before a certificate needs it: Lean falls back to that kind of recursion without a word.
-/

namespace Ecma.Meta

open Lean Elab Command

/-- What the kernel does not compute with. -/
def notComputed : List Lean.Name :=
  [``WellFounded.fix, ``WellFounded.Nat.fix, ``Acc.rec, ``Classical.choice, ``Float, ``USize]

/-- Functions that the kernel has an implementation of, so that their definitions do not matter. -/
def builtIn : List Lean.Name :=
  [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.gcd, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
   ``Nat.shiftLeft, ``Nat.shiftRight, ``Nat.pow]

/-- The first constant that the kernel does not compute with, among those that `roots` compute with, and the constants on the way
to it, the last first. -/
def firstNotComputed (env : Environment) (roots : List Lean.Name) : Option (List Lean.Name) := Id.run do
  let mut seen : NameSet := .empty
  let mut todo := roots.map fun r => [r]
  while true do
    match todo with
    | [] => return none
    | [] :: rest => todo := rest
    | way@(c :: _) :: rest =>
      todo := rest
      if notComputed.contains c then return some way
      if seen.contains c || builtIn.contains c then continue
      seen := seen.insert c
      let value? := match env.find? c with
        | some (.defnInfo d) => some d.value
        | some (.opaqueInfo d) => some d.value
        | _ => none
      if let some value := value? then
        todo := value.getUsedConstants.toList.map (· :: way) ++ todo
  return none

elab "kernel_reducible " ids:ident,+ : command => do
  let roots ← ids.getElems.toList.mapM fun id => liftCoreM (realizeGlobalConstNoOverloadWithInfo id.raw)
  if let some way := firstNotComputed (← getEnv) roots then
    throwError "the kernel does not compute with {way.head!}, which {way.getLast!} needs: {way}"

end Ecma.Meta

import Ecma.Meta.Decide
import Web.Idl.Attributes

/-!
# What the cases for IDL fragments are read with

A definition of each kind that `RulesTest` and `MembersTest` put beside a fragment, and what a fragment breaks then. -/

namespace Web.Idl.RulesTest

open Ecma

/-- `[Exposed=*] interface I {}; dictionary D { long a; };`, which the cases are read with. -/
def around : Fragments :=
  [.holder ⟨.interface, false, t%"I", none, [], [.mk t%"Exposed" .wildcard], 0⟩,
   .dictionary ⟨false, t%"D", none, [⟨t%"a", .plain t%"long" [], false, none, []⟩], []⟩]

/-- What a fragment breaks beside `around`; none when it is no fragment. -/
def breaks (text : Text) : Option (List Name) := match definitions text with
  | .ok all => some (Rules.broken (around ++ all))
  | .error _ => none

/-- spec 020 FR2: what the cases are read with is what the reader gives for these words. -/
theorem around_is_read :
    (match definitions t%"[Exposed=*] interface I {}; dictionary D { long a; };" with
      | .ok [.holder ⟨.interface, false, i, none, [], [.mk e .wildcard], 0⟩, .dictionary ⟨false, d, none, [⟨a, .plain long [], false, none, []⟩], []⟩] =>
        [i, e, d, a, long] == [t%"I", t%"Exposed", t%"D", t%"a", t%"long"]
      | _ => false) = true := by kernel_decides

/-- An interface with these members. -/
def withMembers (members : Text) : Option (List Name) := breaks (t%"[Exposed=*] interface A { " ++ members ++ t%" };")

end Web.Idl.RulesTest

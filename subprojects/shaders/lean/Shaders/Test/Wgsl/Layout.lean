import Shaders.Wgsl.Check.Program
import Shaders.Wgsl.Gen.ExamplesTest

/-!
# Tests of how values lie in memory

The offsets, alignments and sizes that the comments of WGSL's examples have, for the structures of whole modules. The rows of the table are in `Rules.lean`.
-/

namespace Shaders.Test.Wgsl.Layout

open Shaders.Wgsl

/-- The number in the parentheses behind a word: 24 for `size` in `align(8)  size(24)`. -/
def numberAfter (word line : String) : Option Nat := match line.splitOn (word ++ "(") with
  | _ :: rest :: _ => (rest.splitOn ")").head?.bind fun digits => digits.trimAscii.toString.toNat?
  | _ => none

/-- What the comments of an example say of the structure with a name and of its members, each with its offset, its alignment and its size. -/
def saidOf (code name : String) : Option (Option Nat × Option Nat) × List (Option Nat × Option Nat × Option Nat) :=
  let lines := code.splitOn "\n"
  let lines := (lines.dropWhile fun l => !l.startsWith s!"struct {name} ").takeWhile (· ≠ "}")
  let isMember (l : String) : Bool := l.contains ':' ∧ !(l.contains "--")
  (lines.head?.map fun l => (numberAfter "align" l, numberAfter " size" l),
    (lines.drop 1).filter isMember |>.map fun l => (numberAfter "offset" l, numberAfter "align" ((l.splitOn "offset").getLast?.getD ""), numberAfter " size" l))

/-- spec 067 FR1: the structures of the examples in §13.3.4 and §14.4.2 have the offsets, alignments and sizes that their comments say. -/
def layouts_are_those_of_the_examples : Bool :=
  [("13.3.4/2", ["PointLight", "LightStorage"]), ("14.4.2/1", ["A", "B"]), ("14.4.2/2", ["A", "B"])].all fun (place, names) =>
    match Gen.examples.find? (·.place = place) with
    | none => false
    | some e => match createModule e.code with
      | .error _ => false
      | .ok c => names.all fun name => match c.program.types.structure? name with
        | none => false
        | some s =>
          let Γ := c.program.types
          let said := saidOf e.code name
          -- A comment that says nothing of a size is about one that is not known.
          let agrees (own said : Option Nat) : Bool := said.isNone ∨ own = said
          said.2.length = s.members.length ∧ said.1.any (fun (align, size) => agrees (s.layout.map (·.1)) align ∧ agrees (s.layout.map (·.2)) size) ∧
            ((s.members.zip s.offsets).zip said.2).all fun ((m, offset), (offset', align, size)) =>
              agrees (some offset) offset' ∧ agrees ((Γ.measureMember m).map (·.1)) align ∧ agrees ((Γ.measureMember m).map (·.2)) size

#guard layouts_are_those_of_the_examples

end Shaders.Test.Wgsl.Layout

import Ecma.Gen.Es2026.AnnexB.Program
import Node.Gen.Program

/-! The bindings of Node beside ECMA-262. -/

namespace Node.LinkTest
open Ecma Ecma.Notation

-- spec 021 FR1: the bindings and ECMA-262 link: no name of one is one of the other.
#guard (Program.link [Ecma.Gen.Es2026.AnnexB.program, Node.Gen.program]).isOk

/-- The algorithms of the functions that an object is or has: itself, its members, and what its accessors call. -/
def functionsOf (i : Intrinsic) : List Name :=
  let of : Option PropValue → List Name
    | some (.function f) => [f.alg]
    | _ => []
  let own : List Name := match i.kind with
    | .function f => [f.alg]
    | _ => []
  own ++ i.properties.flatMap fun
    | .data _ v .. => of (some v)
    | .accessor _ get set .. => of get ++ of set
    | .only .. => []

/-- The functions of the objects of a program that it does not declare. -/
def undeclared (p : Program) : List Name :=
  p.intrinsics.toList.flatMap fun (_, i) => (functionsOf i).filter fun f => (p.algs.find? f).isNone

-- spec 021 FR1: every function that a binding has is declared, so that one without a definition stops with its name.
#guard undeclared Node.Gen.program == []

/-- The functions that something outside of the objects names. -/
def named : List Name :=
  Node.Gen.made.map (·.alg) ++ (Node.Gen.native.flatMap fun n => n.get.toList ++ n.set.toList) ++ Node.Gen.receivers.toList.map (·.1)

-- spec 021 FR1: what C++ makes and what it is asked for are declared, and a class of which something takes the objects is there.
#guard named.all fun f => (Node.Gen.program.algs.find? f).isSome
#guard Node.Gen.receivers.toList.all fun (_, c) => (Node.Gen.classes.find? c).isSome

end Node.LinkTest

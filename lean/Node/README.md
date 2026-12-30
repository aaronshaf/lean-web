# Node

The Node environment. Node's own JavaScript runs as it is, and what that asks of C++ is written here, from Node's source. Spec [021](../../specs/021-node/spec.md), and its [plan](../../specs/021-node/plan.md).

`Gen/` has what a program reads from Node's C++: every binding with its functions, classes and constants. Nothing runs yet: each function is declared with its place in the source, and its definition is still to be written.

## Use it from Lean

**No Node program runs yet.** What there is today is the list of what `internalBinding('…')` gives to Node's own JavaScript, as objects of the notation that ECMA-262 is written in:

```lean
import Node.Gen.Program

open Ecma.Notation

/-- How many functions something in a binding has, and how many other members. -/
def count (path : String) : Option (Nat × Nat) :=
  (Node.Gen.program.intrinsics.find? (Ecma.Name.ofString s!"internalBinding.{path}")).map fun object =>
    let isFunction : PropertyDef → Bool
      | .data _ (.function _) .. => true
      | _ => false
    ((object.properties.filter isFunction).length, (object.properties.filter (!isFunction ·)).length)

#eval count "fs"
-- some (47, 8)
#eval count "tcp_wrap.TCP.prototype"
-- some (13, 1)
#eval count "constants.os.signals"
-- some (0, 33)
#eval count "no_such"
-- none
```

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Node`. `cargo xtask coverage Node` says how much of it is written.

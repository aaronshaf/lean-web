# Node

The Node environment. Node's own JavaScript runs as it is, and what that asks of C++ is Lean, made from Node's source. Spec [021](../../specs/021-node/spec.md), and its [plan](../../specs/021-node/plan.md).

`Gen/` has what a program reads from Node's source: every binding with its functions, classes and constants, and llhttp and nghttp2, the two libraries of C behind `http` and `http2`, function by function. `Cpp/` has what that C stands on: a memory of bytes, the numbers of C, and what C's own library does.

## Use it from Lean

**No Node program runs yet.** There is the list of what `internalBinding('…')` gives to Node's own JavaScript, as objects of the notation that ECMA-262 is written in:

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

And there are the functions of llhttp and nghttp2, each a Lean function under its name in C. The memory is a value: a function that writes into a structure gives back the memory with that in it. What C gives no meaning stops, with the reason:

```lean
import Node.Gen.Nghttp2.All
import Node.Gen.Nghttp2.Variables

open Node.Cpp Node.Gen.Nghttp2

/-- What a function gives, on a memory that has nothing but nghttp2's own variables. -/
def answer {α : Type} (program : M α) : Except Stop α :=
  (program.run variables).map (·.1)

/-- The four bytes of a number in a frame, as `nghttp2_get_uint32` reads them. -/
def number (bytes : List UInt8) : Except Stop UInt32 :=
  answer do nghttp2_get_uint32 (← allocWith (bytes.map Byte.number).toArray)

#eval number [0, 0, 1, 2]
-- Except.ok 258
#eval number [0, 0, 1]
-- Except.error (Node.Cpp.Stop.undefined "a read outside of an object")

/-- The text of one of its errors. -/
def text (code : Int32) : Except Stop String := do
  return String.fromUTF8! ⟨(← answer do Library.bytesAt (← nghttp2_strerror code)).toArray⟩

#eval text (-505)
-- Except.ok "Protocol error"
#eval text (-1)
-- Except.ok "Unknown error code"

/-- The places of a structure have names. -/
example : at_nghttp2_nv_value = 8 := rfl
```

What such a function calls of others, and what a pointer to a function leads to, comes in as its first argument (`Outside`): a callback is whatever you say that it does. `cargo xtask differential libraries` calls every function with values that a search makes up, here and in the same C as clang compiles it, and compares every byte.

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `lake build Node`. `cargo xtask coverage Node` says how much of it is written: every function that a program of Node reaches counts.

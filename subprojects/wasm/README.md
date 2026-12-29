# WebAssembly

The core language of WebAssembly, from its formal source, and the machine that runs it. Its JavaScript and Web APIs are in the main project.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

**No module can be read, checked or run yet.** What is here are the definitions of the WebAssembly standard, generated from its own formal source: its types and modules, its grammars, its validation and execution rules, and its arithmetic. You can write modules as Lean values, calculate, and prove things.

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Wasm`.

```lean
import Wasm.Gen.NumericsScalar

open Wasm

-- i32.add wraps around, and i32.div_s by zero traps
#eval Spec.iadd_ 32 0xFFFFFFFF 2
-- 0x00000001#32
#eval Spec.idiv_ 32 .S 1 0
-- some none

/-- Dividing by zero traps, whatever is divided. -/
example (a : iN 32) : Spec.idiv_ 32 .U a 0 = some none := by
  simp [Spec.idiv_]
```

A name in `Spec` is the standard's own: `$iadd_` is `Spec.iadd_`. The outer `some` says that the standard has an answer, and the inner `none` is the trap.

**What can be calculated today:** adding, subtracting, multiplying and comparing integers, saturating addition and subtraction, and which divisions trap. The standard defines the rest only in its prose, and that has no definition here yet: the result of a division, everything with floats, shifts, rotations and the operations on bits, and the conversions. Those functions are `opaque`: nothing can be proved about them, and what `#eval` prints for them means nothing. They come next.

- [Spec 016](specs/016-webassembly/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Wasm/` is its library, `Wasm`. It imports nothing but Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data, `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Wasm
cargo xtask full-check --cycle --sub-project wasm
```

# WebAssembly

The core language of WebAssembly, from its formal source, and the machine that runs it. Its JavaScript and Web APIs are in the main project.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

**No module can be read, checked or run yet.** What is here are the definitions of the WebAssembly standard, generated from its own formal source: its types and modules, its grammars, its validation and execution rules, and its arithmetic. You can write modules as Lean values, calculate, and prove things.

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Wasm`.

```lean
import Wasm.Gen.NumericsScalar

open Wasm

-- i32.add wraps around; i32.div_s rounds toward zero, and by zero it traps
#eval Spec.iadd_ 32 0xFFFFFFFF 2
-- 0x00000001#32
#eval Spec.idiv_ 32 .S (-7) 2
-- some (some 0xfffffffd#32)
#eval Spec.idiv_ 32 .S 1 0
-- some none

/-- 1/10 as an `f32`: the nearest number that there is. -/
def tenth : Option (fN 32) := Spec.float_ 32 (1 / 10)

#eval tenth.bind (Spec.fval_ 32)
-- some (13421773 : Rat)/134217728
#eval tenth.bind (Spec.fbytes_ 32)
-- some [205, 204, 204, 61]
```

A name in `Spec` is the standard's own: `$iadd_` is `Spec.iadd_`, and `N` comes first, so `Spec.iadd_ 64` is `i64.add`. A number of N bits is Lean's own `BitVec N`; 0xfffffffd is -3. The outer `some` says that the standard has an answer, and the inner `none` is the trap. Where it allows several answers, such as the NaN of 0/0, you get all of them in a list.

**Prove something about it.** `Wasm.Integers` has what each operation on integers is in Lean's own terms, so everything that Lean knows about bits can be used:

```lean
import Wasm.Integers

open Wasm

/-- Shifting left by one doubles a number, by the standard's definitions of `i32.shl` and `i32.add`. -/
example (a : iN 32) : Spec.ishl_ 32 a 1 = some (Spec.iadd_ 32 a a) := by
  rw [Integers.ishl_ (by decide)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Spec.iadd_, Nat.shiftLeft_eq, Nat.mul_two]
```

For floats, `Wasm.Numbers.float_iff` says that `Spec.float_` rounds as the standard defines it, for every rational number, and `Wasm.Nans.mem_nans` which NaNs an operation can give.

**What can be calculated today:** every operation on integers, floats and vectors, and every conversion, exactly as the standard defines them. Where its text contradicts itself, [DIFFERENCES.md](../../DIFFERENCES.md#webassembly) says what runs here. **Not there yet:** a function that reads a module from its bytes or its text, one that checks it, and one that runs it. They come in that order.

- [Spec 016](specs/016-webassembly/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Wasm/` is its library, `Wasm`. It imports nothing but Lean's own library.
- `crates/spectec` reads the standard's formal source, and `crates/wasm-gen` writes `lean/Wasm/Gen/` from it. `spec-data/` has the corrections of the standard's text, and which theorem says what each of its sentences says.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Wasm
cargo xtask full-check --cycle --sub-project wasm
```

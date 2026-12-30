# WebAssembly

The core language of WebAssembly, from its formal source, and the machine that runs it. Its JavaScript and Web APIs are in the main project.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

**A module can be read from its bytes; it can't be checked or run yet.** The definitions of the WebAssembly standard are here too, generated from its own formal source: its types and modules, its grammars, its validation and execution rules, and its arithmetic. You can write modules as Lean values, calculate, and prove things.

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Wasm`.

**Read a module.** `Binary.decode` takes the bytes of a `.wasm` file, and gives the module or says what is wrong with them, and where:

```lean
import Wasm.Binary.Modules

open Wasm

/-- `(module (func (export "add") (param i32 i32) (result i32) (i32.add (local.get 0) (local.get 1))))` -/
def add : ByteArray := ⟨#[
  0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
  0x01, 0x07, 0x01, 0x60, 0x02, 0x7F, 0x7F, 0x01, 0x7F,
  0x03, 0x02, 0x01, 0x00,
  0x07, 0x07, 0x01, 0x03, 0x61, 0x64, 0x64, 0x00, 0x00,
  0x0A, 0x09, 0x01, 0x07, 0x00, 0x20, 0x00, 0x20, 0x01, 0x6A, 0x0B]⟩

/-- How many instructions each function has, and what the module exports. -/
def about (bytes : ByteArray) : String := match Binary.decode bytes with
  | .ok m => s!"{m.funcs.map (·.expr.length)} {m.exports.map fun e => String.ofList e.name}"
  | .error why => toString why

#eval about add
-- "[3] [add]"
#eval about (add.extract 0 40)
-- "a length reaches beyond the end (at byte 32)"
#eval about "<html>".toUTF8
-- "the first four bytes are not those of a module (at byte 0)"

-- What is read is what the standard's grammar derives from these bytes, and there is no other module
example (bytes : ByteArray) (m : Module) : Binary.decode bytes = .ok m ↔ Spec.Bmodule bytes.data.toList m := Binary.decode_iff
```

A few bytes can ask for billions of locals, so a program that reads what others send gives a limit, as in `Binary.decode bytes { locals := some 50000 }`. It counts the locals that a function declares, and not its parameters. The limit of 50,000 in the JavaScript API counts both, so a module that is read with this one can still be too large for a browser.

**Calculate as the standard does:**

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

**Use a store as an embedder does.** `Wasm.Embed` has the operations of the standard's embedding interface, each under its name there. What a run would need, such as `func_invoke`, is a relation for now: you can state and prove what it gives, and can't run it.

```lean
import Wasm.Embed

open Wasm

/-- A memory of one page, with 42 at the address 7. -/
def written : Option (Store × MemAddr) := do
  let (s, a) := Embed.mem_alloc Embed.store_init (.PAGE .I32 (.mk 1 none))
  return (← Embed.mem_write s a 7 42, a)

#eval written.bind fun (s, a) => Embed.mem_read s a 7
-- some 42
#eval written.bind fun (s, a) => Embed.mem_read s a 65536
-- none

-- What is written is read, whatever the store and the address
example {s s' : Store} {a : MemAddr} {i : U64} {b : Byte} (h : Embed.mem_write s a i b = some s') : Embed.mem_read s' a i = some b := by
  simpa using Embed.mem_read_write (a' := a) (j := i) h
```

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

**What can be calculated today:** every operation on integers, floats and vectors, and every conversion, exactly as the standard defines them. Where its text contradicts itself, [DIFFERENCES.md](../../DIFFERENCES.md#webassembly) says what runs here. **Not there yet:** a function that reads a module from its text, one that checks a module, and one that runs it. They come in that order.

- [Spec 016](specs/016-webassembly/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Wasm/` is its library, `Wasm`. It imports nothing but Lean's own library.
- `crates/spectec` reads the standard's formal source, `crates/wasm-gen` writes `lean/Wasm/Gen/` from it, and `crates/wasm-tests` asks the library what the core suite says: `cargo xtask conformance wasm/core`. `spec-data/` has the corrections of the standard's text, and which theorem says what each of its sentences says.

To build it and to check it alone, from the root of the repository:

```
cargo xtask build Wasm
cargo xtask full-check --cycle --sub-project wasm
```

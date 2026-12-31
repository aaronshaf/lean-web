/-!
# What the overviews of the proposals show

A lock that is one number in a shared memory, and data that is written once for whoever imports the memory later (threads), as modules of our own; and the addition that says whether it overflowed (wide
arithmetic), as its overview has it. `Wasm.Test.Threads` and `Wasm.Test.WideSentences` run them (spec 016 FR4, FR7).
-/

namespace Wasm.Examples

/-- The lock at an address is 0 when nobody has it and 1 when somebody has. `try` gives 1 to the one who gets it; `lock` waits until it does; `unlock` gives it back and wakes one that waits. -/
def lock : String := "
  (import \"host\" \"shared\" (memory 1 1 shared))
  (func $try (export \"try\") (param $at i32) (result i32) (i32.eqz (i32.atomic.rmw.cmpxchg (local.get $at) (i32.const 0) (i32.const 1))))
  (func (export \"lock\") (param $at i32)
    (block $mine (loop $again
      (br_if $mine (call $try (local.get $at)))
      (drop (memory.atomic.wait32 (local.get $at) (i32.const 1) (i64.const -1)))
      (br $again))))
  (func (export \"unlock\") (param $at i32)
    local.get $at i32.const 0 i32.atomic.store
    local.get $at i32.const 1 memory.atomic.notify drop)"

/-- A module that has the memory and its data. -/
def withData : String := "(memory (export \"shared\") 1) (data (i32.const 8) \"abc\")"

/-- One that only imports the memory. -/
def without : String := "
  (import \"data\" \"shared\" (memory 1))
  (func (export \"get\") (param $at i32) (result i32) (i32.load8_u (local.get $at)))
  (func (export \"set\") (param $at i32) (param $byte i32) (i32.store8 (local.get $at) (local.get $byte)))"

/-- The function of the overview of wide arithmetic, in a module that exports it. -/
def overflowingAdd : String :=
  "(module (func $\"u64::overflowing_add\" (export \"f\") (param i64 i64) (result i64 i64) (i64.add128 (local.get 0) (i64.const 0) (local.get 1) (i64.const 0))))"

end Wasm.Examples

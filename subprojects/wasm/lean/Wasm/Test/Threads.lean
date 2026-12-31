import Wasm.Embedding
import Wasm.Test.Examples
import Wasm.Test.Runs
import Wasm.Threads.Soundness

/-!
# Shared memories in use

What the examples of the threads proposal's overview show (`Wasm.Test.Examples`): a lock that is one number in a shared memory, and data that is written once, for whoever imports the memory later. One thread of a
cluster runs here at a time, and a test stands for the others: it says when a thread that waits goes on.
-/

namespace Wasm.Test.Threads

open Wasm.Embedding Wasm.Examples

def features : Features := { threads := true }

/-- A module that is valid with threads on, in a store, with its imports. Its segments have run. -/
def instance? (s : Machine.Store) (text : String) (imports : List ExternAddr) : Option (Machine.Store × Nat) := do
  let m ← (Text.parse text features).toOption
  let _ ← module_validate m features
  let (i, c) ← (module_instantiate .deterministic s m imports).toOption
  match run .deterministic 1000 c with
  | .ends s (.values _) => some (s, i)
  | _ => none

/-- Where the call of an export comes to. -/
def called (s : Machine.Store) (i : Nat) (name : String) (arguments : List Nat) : Option Paused := do
  let .FUNC a ← instance_export s i name.toList | none
  return run .deterministic 1000 (← func_invoke s a (arguments.map Machine.i32))

/-- The store after a call that ends, and the numbers that it gives. -/
def ended : Option Paused → Option (Machine.Store × List Val)
  | some (.ends s (.values vs)) => some (s, vs)
  | _ => none

/-! ## A lock -/

/-- A store with one shared page, and two instances of the lock on it: one for each of two threads. -/
def twoThreads : Option (Machine.Store × Nat × Nat) := do
  let (s, a) ← mem_alloc .deterministic {} (.PAGE .I32 ⟨1, some 1⟩ (some .SHARED))
  let (s, one) ← instance? s lock [.MEM a]
  let (s, other) ← instance? s lock [.MEM a]
  return (s, one, other)

/-- spec 016 FR7: of two threads one gets the lock. The other one waits at its address for as long as the number there is 1, without an end, and once it was woken it gets the lock. -/
def a_lock_has_one_owner : Bool := ((do
  let (s, one, other) ← twoThreads
  let (s, first) ← ended (called s one "try" [64])
  let (s, second) ← ended (called s other "try" [64])
  let some (.waits 0 64 32 1 none waiting) := called s other "lock" [64] | none
  -- The one who has it gives it back, and asks for one thread to be woken.
  let some (.notifies 0 64 1 waking) := called waiting.store one "unlock" [64] | none
  let (s, _) ← ended (some (run .deterministic 1000 (answered waking [Machine.i32 1])))
  -- It is free now, and who waited goes on in the store as it is.
  let (s, _) ← ended (some (run .deterministic 1000 { answered waiting [Machine.i32 0] with store := s }))
  let (_, third) ← ended (called s one "try" [64])
  return first = [Machine.i32 1] ∧ second = [Machine.i32 0] ∧ third = [Machine.i32 0]) : Option Bool) = some true

#guard a_lock_has_one_owner

/-- spec 016 FR7: `lock` ends at once where nobody has the lock, and `unlock` makes it free again. -/
def a_free_lock_is_taken : Bool := ((do
  let (s, one, other) ← twoThreads
  let (s, none_) ← ended (called s one "lock" [0])
  let (s, taken) ← ended (called s other "try" [0])
  let some (.notifies 0 0 1 waking) := called s one "unlock" [0] | none
  let (s, _) ← ended (some (run .deterministic 1000 (answered waking [Machine.i32 0])))
  let (_, free) ← ended (called s other "try" [0])
  return none_ = [] ∧ taken = [Machine.i32 0] ∧ free = [Machine.i32 1]) : Option Bool) = some true

#guard a_free_lock_is_taken

/-! ## Data that is written once -/

/-- spec 016 FR7: a second instance of the module without data leaves what was written in between, and one of the module with data writes its own. -/
def data_is_written_once : Bool := ((do
  let (s, data) ← instance? {} withData []
  let memory ← instance_export s data "shared".toList
  let (s, first) ← instance? s without [memory]
  let (s, before) ← ended (called s first "get" [9])
  let (s, _) ← ended (called s first "set" [9, 0])
  let (s, second) ← instance? s without [memory]
  let (s, after) ← ended (called s second "get" [9])
  let (s, again) ← instance? s withData []
  let (s, third) ← instance? s without [← instance_export s again "shared".toList]
  let (_, other) ← ended (called s third "get" [9])
  return before = [Machine.i32 98] ∧ after = [Machine.i32 0] ∧ other = [Machine.i32 98]) : Option Bool) = some true

#guard data_is_written_once

end Wasm.Test.Threads

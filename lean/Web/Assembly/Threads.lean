import Ecma.MemoryModel
import Wasm.Threads.Memory

/-!
# One memory model for a page's two languages

A page's JavaScript and its WebAssembly can work on one shared memory (spec 016 FR7): the threads proposal's `Memory` objects have a SharedArrayBuffer over the memory's bytes. So what a thread of
WebAssembly does there are events of ECMA-262's memory model too (§29), beside those of the language: `candidate` makes a candidate execution of the actions of several agents, and
`Ecma.MemoryModel.Execution` says which ones are valid.
-/

namespace Web.Assembly.Threads

open Ecma.MemoryModel
open Wasm (Act Location Region StoreVal)

/-- The Shared Data Blocks of a memory: its bytes, and its length, which a growable SharedArrayBuffer has as a block of 8 bytes ([[ArrayBufferByteLengthData]]). -/
def block : Region → Nat
  | .DATA a => 2 * a
  | .LEN a => 2 * a + 1

/-- A stored value as bytes: a length is a number of 8 bytes, the lowest first. -/
def bytes : StoreVal → List Nat
  | .CONTENT bs => bs.map (·.toNat)
  | .LENGTH n => (List.range 8).map fun i => n / 256 ^ i % 256

def order : Wasm.Ord → Order
  | .UNORD => .unordered
  | .SEQCST => .seqCst
  | .INIT => .init

/-- Where the bytes of a location begin. A length has one place, which is the beginning of its block. -/
def start (l : Location) : Nat := match l.region with
  | .DATA _ => l.nat
  | .LEN _ => 0

/-- The Shared Data Block event that an action is. What an atomic instruction writes is known with what it read, so its [[ModifyOp]] gives that. -/
def event? : Act → Option SharedDataBlockEvent
  | .ARD o l v noTear => some { access := .read, order := order o, noTear := noTear.isSome || o == .SEQCST, block := block l.region, byteIndex := start l, elementSize := (bytes v).length }
  | .AWR o l v noTear => some
      { access := .write, order := order o, noTear := noTear.isSome || o == .SEQCST, block := block l.region, byteIndex := start l, elementSize := (bytes v).length, payload := bytes v }
  | .ARMW l _ w => some
      { access := .readModifyWrite, order := .seqCst, noTear := true, block := block l.region, byteIndex := start l, elementSize := (bytes w).length, payload := bytes w, modifyOp := fun _ new => new }
  | _ => none

/-- What a read found, in an action. -/
def found? (a : Act) : Option (List Nat) := a.read?.map bytes

/-- What several agents did, action by action, as a candidate execution. The action `j` of the agent `i` of `n` is the event `i + n * j`. -/
def candidate (agents : List (Nat × List Act)) : CandidateExecution :=
  let n := agents.length
  { eventsRecords := agents.zipIdx.map fun ((signifier, acts), i) =>
      { agentSignifier := signifier, eventList := (List.range acts.length).map (i + n * ·), agentSynchronizesWith := [] }
    chosenValues := agents.zipIdx.flatMap fun ((_, acts), i) => acts.zipIdx.filterMap fun (a, j) => (found? a).map (⟨i + n * j, ·⟩)
    what := fun e => match (do event? (← (← agents[e % n]?).2[e / n]?)) with
      | some s => .shared s
      | none => .host }

/-- spec 016 FR7: an access of the data touches the same bytes in both models. -/
theorem same_bytes {act : Act} {e : SharedDataBlockEvent} (h : event? act = some e) {a : Wasm.MemAddr} {l : Location} (at_ : act.location? = some l) (data : l.region = .DATA a)
    (bytes_ : (∀ v, act.read? = some v → ∃ bs, v = .CONTENT bs) ∧ (∀ v, act.write? = some v → ∃ bs, v = .CONTENT bs)) (same : ∀ l r w, act = .ARMW l r w → r.size = w.size) (k : Nat) :
    act.Touches k ↔ e.Touches (block l.region) k := by
  cases act with
  | ARD o l' v m =>
    obtain rfl := Option.some.inj h
    obtain rfl := Option.some.inj at_
    obtain ⟨bs, rfl⟩ := bytes_.1 _ rfl
    simp [Act.Touches, Act.location?, Act.read?, Act.write?, StoreVal.size, SharedDataBlockEvent.Touches, SharedDataBlockEvent.memoryRange, start, data, bytes, Membership.mem]
  | AWR o l' v m =>
    obtain rfl := Option.some.inj h
    obtain rfl := Option.some.inj at_
    obtain ⟨bs, rfl⟩ := bytes_.2 _ rfl
    simp [Act.Touches, Act.location?, Act.read?, Act.write?, StoreVal.size, SharedDataBlockEvent.Touches, SharedDataBlockEvent.memoryRange, start, data, bytes, Membership.mem]
  | ARMW l' r w =>
    obtain rfl := Option.some.inj h
    obtain rfl := Option.some.inj at_
    obtain ⟨bs, rfl⟩ := bytes_.2 _ rfl
    have := same _ _ _ rfl
    simp only [StoreVal.size] at this
    simp [Act.Touches, Act.location?, Act.read?, Act.write?, StoreVal.size, SharedDataBlockEvent.Touches, SharedDataBlockEvent.memoryRange, start, data, bytes, this, Membership.mem]
  | _ => cases h

end Web.Assembly.Threads

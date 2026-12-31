import Wasm.Gen.ExecutionInstructions
import Wasm.Gen.ExecutionModules

/-!
# Threads

The chapter on the runtime of the threads proposal (`core/exec/runtime`, Events and Reduction): threads that share a store, the events that their steps emit, and what a new thread is.
`Spec.Step` and `Spec.Step_shared` say what one instruction does and which actions it performs. A step of a thread here is one of these in its context, and a step of a configuration is one of
some thread, at a time of its own. `Wasm.Threads.Memory` says which of the runs that these rules allow agree on what was in a shared memory.

The proposal's page has no licence for quotations here, so its sections are cited, and its rules are in our own words.
-/

namespace Wasm.Threads

/-- A time stamp (Time Stamps): one of an infinite set, of which only the order can be seen. `Orders` has the two orders. -/
abbrev Time := Nat

/-- The orders between time stamps: `total` says which one is earlier for every pair, and `happensBefore` only where something makes it so. -/
structure Orders where
  total : Time → Time → Prop
  happensBefore : Time → Time → Prop

/-- What the text asks of the orders: the first is a strict total one, and the second is part of it and goes on from one to the next. -/
structure Orders.Lawful (o : Orders) : Prop where
  irrefl : ∀ h, ¬o.total h h
  trans : ∀ a b c, o.total a b → o.total b c → o.total a c
  connected : ∀ a b, a = b ∨ o.total a b ∨ o.total b a
  before : ∀ a b, o.happensBefore a b → o.total a b
  beforeTrans : ∀ a b c, o.happensBefore a b → o.happensBefore b c → o.happensBefore a c

/-- An event (Events, 4): the actions of one step, the time of the event before it in its thread, and its own. -/
structure Event where
  acts : List Act
  previous : Time
  time : Time

/-- A thread (Configurations, 5): its frame, its instructions, and when it was active last. -/
structure Thread where
  frame : Frame
  instrs : List Instr
  time : Time

/-- A configuration of all threads. -/
structure Config where
  store : Store
  threads : List Thread

/-- One step of a thread with its actions (Local Reduction). A step of the core has none. -/
inductive Step (H : Host) (P : Choices) : Wasm.Config → List Act → Wasm.Config → Prop where
  | core {c c' : Wasm.Config} : Spec.Step H P c c' → Step H P c [] c'
  | shared {z : State} {acts : List Act} {is is' : List Instr} : Spec.Step_shared z acts is is' → Step H P ⟨z, is⟩ acts ⟨z, is'⟩
  /-- Evaluation Contexts, 1, first rule: instructions between values and other instructions. -/
  | among {z z' : State} {acts : List Act} {vals : List Val} {is is' rest : List Instr} :
      Step H P ⟨z, is⟩ acts ⟨z', is'⟩ → Step H P ⟨z, vals.map Val.toInstr ++ is ++ rest⟩ acts ⟨z', vals.map Val.toInstr ++ is' ++ rest⟩
  | label {z z' : State} {acts : List Act} {n : Nat} {after is is' : List Instr} :
      Step H P ⟨z, is⟩ acts ⟨z', is'⟩ → Step H P ⟨z, [.LABEL n after is]⟩ acts ⟨z', [.LABEL n after is']⟩
  | handler {z z' : State} {acts : List Act} {n : Nat} {catches : List Catch} {is is' : List Instr} :
      Step H P ⟨z, is⟩ acts ⟨z', is'⟩ → Step H P ⟨z, [.HANDLER n catches is]⟩ acts ⟨z', [.HANDLER n catches is']⟩
  | legacy {z z' : State} {acts : List Act} {n : Nat} {clauses : List Clause} {is is' : List Instr} :
      Step H P ⟨z, is⟩ acts ⟨z', is'⟩ → Step H P ⟨z, [.LEGACY n clauses is]⟩ acts ⟨z', [.LEGACY n clauses is']⟩
  | delegate {z z' : State} {acts : List Act} {n : Nat} {l : LabelIdx} {is is' : List Instr} :
      Step H P ⟨z, is⟩ acts ⟨z', is'⟩ → Step H P ⟨z, [.DELEGATE n l is]⟩ acts ⟨z', [.DELEGATE n l is']⟩
  | caught {z z' : State} {acts : List Act} {n : Nat} {a : ExnAddr} {is is' : List Instr} :
      Step H P ⟨z, is⟩ acts ⟨z', is'⟩ → Step H P ⟨z, [.CAUGHT n a is]⟩ acts ⟨z', [.CAUGHT n a is']⟩
  /-- Second rule: the instructions of a call, with its own frame. -/
  | frame {s s' : Store} {f f_1 f_2 : Frame} {acts : List Act} {n : Nat} {is is' : List Instr} :
      Step H P ⟨⟨s, f_1⟩, is⟩ acts ⟨⟨s', f_2⟩, is'⟩ → Step H P ⟨⟨s, f⟩, [.FRAME n f_1 is]⟩ acts ⟨⟨s', f⟩, [.FRAME n f_2 is']⟩
  /-- Host Functions, 1: a function of the host is called. What it does while it runs are the steps after it, which other threads can go between. -/
  | hostCall {z : State} {vals : List Val} {a : FuncAddr} {tu : TypeUse} {fi : FuncInst} {name : String} {t_1s t_2s : List ValType} :
      z.store.FUNCS[a]? = some fi → Spec.Expand fi.TYPE (.FUNC t_1s t_2s) → fi.CODE = .HOSTFUNC name → vals.length = t_1s.length →
      Step H P ⟨z, vals.map Val.toInstr ++ [.REF_FUNC_ADDR a, .CALL_REF tu]⟩ [] ⟨z, [.HOSTE t_2s]⟩
  /-- Host Functions, 3 and 8, first rule: the host instantiates a module. -/
  | hostInstantiates {s s' : Store} {f f' : Frame} {m : Module} {xs : List ExternAddr} {is : List Instr} {ts : List ValType} :
      Spec.instantiate H P s m xs ⟨⟨s', f'⟩, is⟩ → Step H P ⟨⟨s, f⟩, [.HOSTE ts]⟩ [] ⟨⟨s', f⟩, [.FRAME 0 f' is, .HOSTE ts]⟩
  /-- 4, second rule: it allocates a function of its own. -/
  | hostAllocates {s s' : Store} {f : Frame} {dt : DefType} {name : String} {mm : ModuleInst} {a : FuncAddr} {ts : List ValType} :
      Spec.allocfunc s dt (.HOSTFUNC name) mm = (s', a) → Step H P ⟨⟨s, f⟩, [.HOSTE ts]⟩ [] ⟨⟨s', f⟩, [.HOSTE ts]⟩
  /-- 5, third rule: it goes on, and may start a thread. -/
  | hostGoesOn {z : State} {ts : List ValType} (acts : List Act) : acts = [] ∨ acts = [.ASPAWN] → Step H P ⟨z, [.HOSTE ts]⟩ acts ⟨z, [.HOSTE ts]⟩
  /-- 6, fourth rule: it returns values of its type. -/
  | hostReturns {z : State} {ts : List ValType} {vals : List Val} :
      vals.length = ts.length → (∀ v t, (v, t) ∈ List.zip vals ts → Spec.Val_ok z.store v t) → Step H P ⟨z, [.HOSTE ts]⟩ [] ⟨z, vals.map Val.toInstr⟩
  /-- 7, last rule: it traps. -/
  | hostTraps {z : State} {ts : List ValType} : Step H P ⟨z, [.HOSTE ts]⟩ [] ⟨z, [.TRAP]⟩

/-- The frame of a new thread, which has no module. -/
def noFrame : Frame := ⟨[], ⟨[], [], [], [], [], [], [], [], []⟩⟩

/-- One step of a configuration with its event (Global Reduction). The time of an event is after the one of the thread's last event. -/
inductive Global (H : Host) (P : Choices) (o : Orders) : Config → Event → Config → Prop where
  /-- 8: a step of one thread. -/
  | step {s s' : Store} {before after : List Thread} {f f' : Frame} {is is' : List Instr} {acts : List Act} {h h' : Time} :
      Step H P ⟨⟨s, f⟩, is⟩ acts ⟨⟨s', f'⟩, is'⟩ → o.happensBefore h h' → .ASPAWN ∉ acts →
      Global H P o ⟨s, before ++ ⟨f, is, h⟩ :: after⟩ ⟨acts, h, h'⟩ ⟨s', before ++ ⟨f', is', h'⟩ :: after⟩
  /-- 10: a step in which the host starts a thread, which begins as code of the host. The event has no action. -/
  | spawn {s s' : Store} {before after : List Thread} {f f' : Frame} {is is' : List Instr} {h h' h'' : Time} :
      Step H P ⟨⟨s, f⟩, is⟩ [.ASPAWN] ⟨⟨s', f'⟩, is'⟩ → o.happensBefore h h' → o.happensBefore h h'' →
      Global H P o ⟨s, before ++ ⟨f, is, h⟩ :: after⟩ ⟨[], h, h'⟩ ⟨s', before ++ ⟨f', is', h'⟩ :: after ++ [⟨noFrame, [.HOSTE []], h''⟩]⟩

/-- Configurations, 6: a thread has terminated when only values are left, or a trap; and an exception that nothing caught, which came with release 3.0. -/
def Thread.IsTerminal (t : Thread) : Prop := ∃ r : Result, t.instrs = Spec.lift_result r

def Config.IsTerminal (c : Config) : Prop := ∀ t ∈ c.threads, t.IsTerminal

end Wasm.Threads

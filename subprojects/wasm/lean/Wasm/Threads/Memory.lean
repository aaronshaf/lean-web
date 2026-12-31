import Wasm.Threads.Steps

/-!
# The memory model of threads

The proposal's chapter on its relaxed memory model (`core/exec/relaxed`): which runs of `Wasm.Threads.Steps` agree on what was in a shared memory. A run is a trace of events, and
the trace is consistent when it is for each region, the length of a memory or its data. This library knows no other language. Where one shares a memory with it, as a page does
(spec 016 FR7), what embeds both makes events of the other model of these.

Where the document's formula cannot be meant, the definition here says so, and `docs/spec-issues/wasm-threads-slips.md` has them all.
-/

namespace Wasm.Threads

/-! ## Of actions (Preliminary Definitions) -/

/-- The location that an action is about. -/
def _root_.Wasm.Act.location? : Act → Option Location
  | .ARD _ l _ _ | .AWR _ l _ _ | .ARMW l _ _ | .AWAIT l _ | .AWOKEN l | .ATIMEOUT l | .ANOTIFY l _ _ => some l
  | _ => none

def _root_.Wasm.Act.ord? : Act → Option Ord
  | .ARD o _ _ _ | .AWR o _ _ _ => some o
  | .ARMW _ _ _ => some .SEQCST
  | _ => none

/-- What an action reads, and what it writes; nothing for one that does neither. -/
def _root_.Wasm.Act.read? : Act → Option StoreVal
  | .ARD _ _ v _ | .ARMW _ v _ => some v
  | _ => none

def _root_.Wasm.Act.write? : Act → Option StoreVal
  | .AWR _ _ v _ | .ARMW _ _ v => some v
  | _ => none

/-- How many places a value takes: a length is one, and bytes are as many as there are. -/
def _root_.Wasm.StoreVal.size : StoreVal → Nat
  | .LENGTH _ => 1
  | .CONTENT bs => bs.length

/-- What is at a place of it: the length as a number, or a byte. -/
def _root_.Wasm.StoreVal.at? : StoreVal → Nat → Option Nat
  | .LENGTH n, 0 => some n
  | .LENGTH _, _ + 1 => none
  | .CONTENT bs, i => bs[i]?.map (·.toNat)

/-- The places that an action touches, from its offset on. -/
def _root_.Wasm.Act.Touches (a : Act) (k : Nat) : Prop :=
  ∃ l, a.location? = some l ∧ l.nat ≤ k ∧ k < l.nat + max ((a.read?.map (·.size)).getD 0) ((a.write?.map (·.size)).getD 0)

/-- Two actions overlap when some place is in both ranges. The formula has the union of the ranges and not what they share, so that an action would overlap with everything. -/
def Overlap (a b : Act) : Prop := ∃ k, a.Touches k ∧ b.Touches k

/-- The same range. -/
def Same (a b : Act) : Prop := ∀ k, a.Touches k ↔ b.Touches k

/-- Two that synchronize: of the same range, and both sequentially consistent. -/
def Syncs (a b : Act) : Prop := Same a b ∧ a.ord? = some .SEQCST ∧ b.ord? = some .SEQCST

/-- Free of tearing: all but a read or a write without the mark that is not sequentially consistent. -/
def _root_.Wasm.Act.TearFree : Act → Prop
  | .ARD o _ _ none | .AWR o _ _ none => o = .SEQCST
  | _ => True

/-- What a wait queue sees of an action: waiting, being woken, running out of time and waking, at a place. -/
def _root_.Wasm.Act.IsSuspension (a : Act) (k : Nat) : Prop := match a with
  | .AWAIT l _ | .AWOKEN l | .ATIMEOUT l | .ANOTIFY l _ _ => l.nat = k
  | _ => False

/-- Raised to events (Preliminary Definitions, 3): the event has an action in this region of which it holds. -/
def Event.Has (e : Event) (r : Region) (p : Act → Prop) : Prop := ∃ a ∈ e.acts, a.location?.map (·.region) = some r ∧ p a

/-- And of two events. -/
def Event.Both (e d : Event) (r : Region) (p : Act → Act → Prop) : Prop := e.Has r fun a => d.Has r fun b => p a b

def Event.Reads (e : Event) (r : Region) : Prop := e.Has r fun a => a.read?.isSome
def Event.Writes (e : Event) (r : Region) : Prop := e.Has r fun a => a.write?.isSome

/-! ## Traces -/

/-- The events of a run, which can go on for ever: the text has them coinductively, and here each is the one after so many steps. -/
abbrev Trace := Nat → Option Event

/-- A trace has an event at some place. -/
def Trace.Mem (t : Trace) (e : Event) : Prop := ∃ i, t i = some e

/-- A pre-execution of a configuration (Traces, 2 and 3): every event is that of the next step; no two have one time, or one time before; and the events are in the order of time. The formula has the
later events before the first one. A run that stops is one whose last configuration makes no step. -/
structure IsPreExecution (H : Host) (P : Choices) (o : Orders) (start : Config) (t : Trace) (run : Nat → Option Config) : Prop where
  begins : run 0 = some start
  steps : ∀ i c, run i = some c → (∃ e c', t i = some e ∧ run (i + 1) = some c' ∧ Global H P o c e c') ∨
    t i = none ∧ run (i + 1) = none ∧ ¬∃ e c', Global H P o c e c'
  ends : ∀ i, run i = none → t i = none ∧ run (i + 1) = none
  distinct : ∀ i j e d, t i = some e → t j = some d → i ≠ j → e.time ≠ d.time ∧ e.previous ≠ d.previous
  ordered : ∀ i j e d, t i = some e → t j = some d → i < j → o.total e.time d.time

/-! ## Consistency -/

section
variable (o : Orders) (t : Trace) (r : Region)

def Before (e d : Event) : Prop := o.happensBefore e.time d.time
def Earlier (e d : Event) : Prop := o.total e.time d.time

/-- Consistency, 5: what the read has at its place `i` is what the write has at the same place `k` of the region. -/
def ValueConsistent (i k : Nat) (R W : Event) : Prop :=
  R.Has r fun a => W.Has r fun b => ∃ la lb v, a.location? = some la ∧ b.location? = some lb ∧ k = la.nat + i ∧
    (a.read?.bind (·.at? i)) = some v ∧ ∃ j, k = lb.nat + j ∧ (b.write?.bind (·.at? j)) = some v

/-- 6: the read is not before the write; the write is before it when they synchronize; and no other write of that place is between them. -/
def HappensBeforeConsistent (k : Nat) (R W : Event) : Prop :=
  ¬Before o R W ∧ (W.Both R r Syncs → Before o W R) ∧
    ∀ W', t.Mem W' → W'.Writes r → Before o W W' → Before o W' R → ¬W'.Has r (·.Touches k)

/-- 7: of the sequentially consistent writes, the read sees the last. Its three lines are about each other write. -/
def LastVisible (R W : Event) : Prop :=
  ∀ W', t.Mem W' → W'.Writes r → Before o W R →
    (Earlier o W W' → Earlier o W' R → W.Both R r Syncs → ¬W'.Both R r Syncs) ∧
    (Before o W W' → Earlier o W' R → ¬W'.Both R r Syncs) ∧
    (Earlier o W W' → Before o W' R → ¬W.Both W' r Syncs)

/-- 4: a read takes its place `i` from a write. The document gives the last premise all writes that the read takes something from, and defines it for one. -/
def ReadsFrom (i : Nat) (R W : Event) : Prop :=
  R ≠ W ∧ t.Mem W ∧ W.Writes r ∧ (∃ k, ValueConsistent r i k R W ∧ HappensBeforeConsistent o t r k R W) ∧ LastVisible o t r R W

/-- 8: a read that is free of tearing takes something from at most one write of the same range that is free of it, too. -/
def NoTear (R : Event) (Ws : List Event) : Prop :=
  R.Has r (·.TearFree) → ∀ W ∈ Ws, ∀ W' ∈ Ws, R.Both W r Same → W.Has r (·.TearFree) → R.Both W' r Same → W'.Has r (·.TearFree) → W = W'

/-- 3: a read takes each of its places from a write. -/
def ReadsEachFrom (R : Event) (Ws : List Event) : Prop :=
  R.Has r (fun a => a.read?.map (·.size) = some Ws.length) ∧ (∀ i W, Ws[i]? = some W → ReadsFrom o t r i R W) ∧ NoTear r R Ws

end

/-- 10 to 13: the queue of a place. `Queue k r waiting events`: with these threads in the queue, by the times at which they began to wait, the events can follow. -/
inductive Queue (r : Region) (k : Nat) : List Time → List Event → Prop where
  | done {ts : List Time} : Queue r k ts []
  | wait {e : Event} {rest : List Event} {ts : List Time} : e.Has r (fun a => ∃ n, a = .AWAIT ⟨r, k⟩ n) → Queue r k (e.time :: ts) rest → Queue r k ts (e :: rest)
  | timeout {e : Event} {rest : List Event} {ts ts' : List Time} : e.Has r (· = .ATIMEOUT ⟨r, k⟩) → Queue r k (ts ++ ts') rest → Queue r k (ts ++ e.previous :: ts') (e :: rest)
  /-- A notify, and the threads that it wakes, which are the ones that wait longest. Fewer than were asked for are woken only when no more wait. -/
  | notify {e : Event} {woken rest : List Event} {ts : List Time} {most : Nat} : e.Has r (· = .ANOTIFY ⟨r, k⟩ woken.length most) → (∀ w ∈ woken, w.Has r (· = .AWOKEN ⟨r, k⟩)) →
      (woken.length < most → ts = []) → Queue r k ts rest → Queue r k (ts ++ woken.map (·.previous)) (e :: woken ++ rest)

/-- 9: the events of a place's queue, in the order of the trace, follow each other; and an order in time between two of them is one of what happens before. The rules are for a trace that ends, and one
that does not is consistent when each of its beginnings is. -/
def SuspensionsConsistent (o : Orders) (t : Trace) (r : Region) (k : Nat) : Prop :=
  ∀ n, ∃ events : List Event, events.Sublist ((List.range n).filterMap t) ∧ (∀ e ∈ (List.range n).filterMap t, e.Has r (·.IsSuspension k) ↔ e ∈ events) ∧
    (Queue r k [] events ∨ ∃ later, Queue r k [] (events ++ later)) ∧ ∀ e ∈ events, ∀ d ∈ events, Earlier o e d → Before o e d

/-- 2: a trace is consistent for a region. -/
structure ConsistentWith (o : Orders) (t : Trace) (r : Region) : Prop where
  suspensions : ∀ k, SuspensionsConsistent o t r k
  reads : ∀ R, t.Mem R → R.Reads r → ∃ Ws, ReadsEachFrom o t r R Ws
  /-- What a memory began with is before everything that touches it. -/
  init : ∀ I e, t.Mem I → t.Mem e → I.Has r (·.ord? = some .INIT) → I ≠ e → I.Both e r Overlap → Before o I e

/-- 1: a trace is consistent when it is for every region. All that is seen of a program belongs to one consistent pre-execution of its configuration (Traces, 4). -/
def Consistent (o : Orders) (t : Trace) : Prop := ∀ r, ConsistentWith o t r

/-- What can be seen of a configuration: the events of a run whose trace is consistent, for some orders of time. -/
def Observable (H : Host) (P : Choices) (start : Config) (t : Trace) : Prop :=
  ∃ o : Orders, o.Lawful ∧ (∃ run, IsPreExecution H P o start t run) ∧ Consistent o t

end Wasm.Threads

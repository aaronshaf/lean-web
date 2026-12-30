import Ecma.Relations

/-!
# The memory model (§29)

"The memory model is defined as relational constraints on Memory events" (§29). Its algorithms ask which events were first, and are no steps that a
program runs: nothing in ECMA-262 calls them. So the chapter is here what it says it is, statements about a candidate execution, in the order of
the text. `Ecma.Machine.Memory` is what a run does, for one execution of them (spec 013 DEC-2).

An event is a number, its identity. What an execution knows of its events is in `CandidateExecution`: the text's Records hold them themselves, but two events with
the same fields are two events, so a List of Records has to say which one is meant.
-/

namespace Ecma.MemoryModel

/-! ## Events (§29.1) -/

/-- The orders of an event (Tables 89 to 91). -/
inductive Order where
  | seqCst
  | unordered
  | init
deriving DecidableEq, Repr

/-- "A Shared Data Block event is either a ReadSharedMemory, WriteSharedMemory, or ReadModifyWriteSharedMemory Record." -/
inductive Access where
  | read
  | write
  | readModifyWrite
deriving DecidableEq, Repr

/-- The bytes of a [[ModifyOp]]: what was read and [[Payload]] give what is written. -/
abbrev ModifyOp : Type := List Nat → List Nat → List Nat

/-- The fields of a Shared Data Block event (Tables 89 to 91). A read has no [[Payload]], and only a read-modify-write has a [[ModifyOp]]. -/
structure SharedDataBlockEvent where
  access : Access
  order : Order
  noTear : Bool
  block : Nat
  byteIndex : Nat
  elementSize : Nat
  payload : List Nat := []
  modifyOp : ModifyOp := fun bytes _ => bytes

/-- "A Memory event is either a Shared Data Block event, Synchronize event, or such a host-specific event." -/
inductive MemoryEvent where
  | shared (e : SharedDataBlockEvent)
  | synchronize
  | host

/-- An event of an execution, by its identity. -/
abbrev Event : Type := Nat

namespace SharedDataBlockEvent

/-- "A read event is either a ReadSharedMemory or a ReadModifyWriteSharedMemory." -/
def isRead (e : SharedDataBlockEvent) : Bool := e.access != .write

/-- "A write event is either a WriteSharedMemory or a ReadModifyWriteSharedMemory." -/
def isWrite (e : SharedDataBlockEvent) : Bool := e.access != .read

/-- "Let the memory range of a Shared Data Block event _e_ be the Set of all integers in the interval from _e_.[[ByteIndex]] (inclusive) to _e_.[[ByteIndex]] +
_e_.[[ElementSize]] (exclusive)." -/
def memoryRange (e : SharedDataBlockEvent) : SetOf Nat := fun i => e.byteIndex ≤ i ∧ i < e.byteIndex + e.elementSize

/-- "Two events' memory ranges are equal when the events have the same [[Block]], [[ByteIndex]], and [[ElementSize]]." -/
def EqualRanges (e d : SharedDataBlockEvent) : Prop := e.block = d.block ∧ e.byteIndex = d.byteIndex ∧ e.elementSize = d.elementSize

/-- "Two events' memory ranges are overlapping when the events have the same [[Block]], the ranges are not equal, and their intersection is non-empty." -/
def OverlappingRanges (e d : SharedDataBlockEvent) : Prop :=
  e.block = d.block ∧ ¬e.EqualRanges d ∧ ∃ i, i ∈ e.memoryRange.inter d.memoryRange

/-- "Two events' memory ranges are disjoint when the events do not have the same [[Block]] or their ranges are neither equal nor overlapping." -/
def DisjointRanges (e d : SharedDataBlockEvent) : Prop := e.block ≠ d.block ∨ ¬e.EqualRanges d ∧ ¬e.OverlappingRanges d

/-- Whether an event is about a byte of a block. The text asks whether the byte's index is in the memory range and leaves the block out, although two blocks have the
same indices (docs/spec-issues/memory-model-slips.md). -/
def Touches (e : SharedDataBlockEvent) (block i : Nat) : Prop := e.block = block ∧ i ∈ e.memoryRange

end SharedDataBlockEvent

/-! ## Records of an execution (§29.2 to §29.4) -/

/-- Table 92: Agent Events Record Fields. -/
structure AgentEventsRecord where
  agentSignifier : Nat
  eventList : List Event
  agentSynchronizesWith : List (Event × Event)

/-- Table 93: Chosen Value Record Fields. -/
structure ChosenValueRecord where
  event : Event
  chosenValue : List Nat

/-- Table 94: Candidate Execution Record Fields; and which Memory event each one is. -/
structure CandidateExecution where
  eventsRecords : List AgentEventsRecord
  chosenValues : List ChosenValueRecord
  what : Event → MemoryEvent

/-- §29.4: "An empty candidate execution is a candidate execution Record whose fields are empty Lists." -/
def CandidateExecution.IsEmpty (x : CandidateExecution) : Prop := x.eventsRecords = [] ∧ x.chosenValues = []

/-- §9.7: "The initial candidate execution is an empty candidate execution whose [[EventsRecords]] field is a List containing, for each agent, an Agent Events
Record whose [[AgentSignifier]] field is that agent's agent signifier, and whose [[EventList]] and [[AgentSynchronizesWith]] fields are empty Lists." -/
def CandidateExecution.initial (agents : List Nat) : CandidateExecution where
  eventsRecords := agents.map fun a => { agentSignifier := a, eventList := [], agentSynchronizesWith := [] }
  chosenValues := []
  what := fun _ => .host

/-! ## Abstract operations (§29.5) -/

namespace CandidateExecution

variable (x : CandidateExecution)

/-- The Shared Data Block event that an event is, if it is one. -/
def shared? (e : Event) : Option SharedDataBlockEvent := match x.what e with
  | .shared s => some s
  | _ => none

/-- §29.5.1 EventSet: "Let _events_ be an empty Set. For each Agent Events Record _aer_ of _execution_.[[EventsRecords]], do: For each Memory event _E_ of
_aer_.[[EventList]], do: Add _E_ to _events_. Return _events_." -/
def eventSet : SetOf Event := x.eventsRecords.foldl (fun events aer => aer.eventList.foldl .add events) .empty

/-- §29.5.2 SharedDataBlockEventSet: the events of EventSet(_execution_) that are Shared Data Block events. -/
def sharedDataBlockEventSet : SetOf Event := fun e => e ∈ x.eventSet ∧ (x.shared? e).isSome = true

/-- §29.5.3 HostEventSet: "Return a new Set containing all elements of EventSet(_execution_) that are not in SharedDataBlockEventSet(_execution_)." -/
def hostEventSet : SetOf Event := x.eventSet.without x.sharedDataBlockEventSet

/-- What `x` says of a Shared Data Block event of the execution. -/
def Is (e : Event) (s : SharedDataBlockEvent) : Prop := e ∈ x.sharedDataBlockEventSet ∧ x.shared? e = some s

end CandidateExecution

/-- What §29.6 and §29.7 say of a candidate execution is about two things more that it does not have itself: its reads-bytes-from is a function that satisfies
some conditions, and there can be several; and its host-synchronizes-with is "a host-provided strict partial order". The text also calls the second one
_execution_.[[HostSynchronizesWith]], a field that Table 94 does not have (docs/spec-issues/memory-model-slips.md). -/
structure Execution extends CandidateExecution where
  readsBytesFrom : Event → List Event
  hostSynchronizesWith : Relation Event

namespace Execution

variable (x : Execution)

mutual
/-- §29.5.4 ComposeWriteEventBytes: the List that it returns for a byte index and the write events _Ws_, where it returns. _byteLocation_ goes up by 1 from each
element of _Ws_ to the next. -/
inductive ComposeWriteEventBytes : (byteIndex : Nat) → (Ws : List Event) → (bytesRead : List Nat) → Prop where
  | done (i : Nat) : ComposeWriteEventBytes i [] []
  /-- "If _W_ is a WriteSharedMemory event, then: Let _byte_ be _W_.[[Payload]][_payloadIndex_]." -/
  | write {i : Nat} {W : Event} {Ws : List Event} {w : SharedDataBlockEvent} {byte : Nat} {bytes : List Nat} (h : x.shared? W = some w) (hw : w.access = .write)
      (hr : i ∈ w.memoryRange) (hb : w.payload[i - w.byteIndex]? = some byte) (rest : ComposeWriteEventBytes (i + 1) Ws bytes) :
      ComposeWriteEventBytes i (W :: Ws) (byte :: bytes)
  /-- "Else: Let _bytes_ be ValueOfReadEvent(_execution_, _W_). Let _bytesModified_ be _W_.[[ModifyOp]](_bytes_, _W_.[[Payload]]). Let _byte_ be
  _bytesModified_[_payloadIndex_]." -/
  | modify {i : Nat} {W : Event} {Ws : List Event} {w : SharedDataBlockEvent} {read : List Nat} {byte : Nat} {bytes : List Nat} (h : x.shared? W = some w)
      (hw : w.access = .readModifyWrite) (hr : i ∈ w.memoryRange) (hv : ValueOfReadEvent W read)
      (hb : (w.modifyOp read w.payload)[i - w.byteIndex]? = some byte) (rest : ComposeWriteEventBytes (i + 1) Ws bytes) :
      ComposeWriteEventBytes i (W :: Ws) (byte :: bytes)

/-- §29.5.5 ValueOfReadEvent: what it returns for a read event, where it returns. Two read-modify-write events that read from each other would have it go on
for ever, and it returns nothing for them. -/
inductive ValueOfReadEvent : (R : Event) → (bytes : List Nat) → Prop where
  | intro {R : Event} {r : SharedDataBlockEvent} {bytes : List Nat} (h : x.shared? R = some r) (hl : (x.readsBytesFrom R).length = r.elementSize)
      (compose : ComposeWriteEventBytes r.byteIndex (x.readsBytesFrom R) bytes) : ValueOfReadEvent R bytes
end

/-! ## Relations of candidate executions (§29.6) -/

/-- "_E_ is before _D_ in List order": some place of _E_ is in front of some place of _D_. -/
def IsBeforeIn (l : List Event) (E D : Event) : Prop := ∃ i j : Nat, i < j ∧ l[i]? = some E ∧ l[j]? = some D

/-- §29.6.1: "For events _E_ and _D_, _E_ is-agent-order-before _D_ in _execution_ if there is some Agent Events Record _aer_ in _execution_.[[EventsRecords]] such that
_aer_.[[EventList]] contains both _E_ and _D_ and _E_ is before _D_ in List order of _aer_.[[EventList]]." It is "the least Relation" for which that is so. -/
def IsAgentOrderBefore : Relation Event := fun E D => ∃ aer ∈ x.eventsRecords, E ∈ aer.eventList ∧ D ∈ aer.eventList ∧ IsBeforeIn aer.eventList E D

/-- §29.6.2: what a reads-bytes-from function satisfies. "For each ReadSharedMemory or ReadModifyWriteSharedMemory event _R_ in SharedDataBlockEventSet(_execution_),
reads-bytes-from(_R_) in _execution_ is a List of length _R_.[[ElementSize]] whose elements are WriteSharedMemory or ReadModifyWriteSharedMemory events _Ws_ such that all of
the following are true. Each event _W_ with index _i_ in _Ws_ has _R_.[[ByteIndex]] + _i_ in its memory range. _R_ is not in _Ws_." -/
structure HasReadsBytesFrom : Prop where
  length : ∀ R r, x.Is R r → r.isRead = true → (x.readsBytesFrom R).length = r.elementSize
  writes : ∀ R r, x.Is R r → r.isRead = true → ∀ i W, (x.readsBytesFrom R)[i]? = some W → ∃ w, x.Is W w ∧ w.isWrite = true ∧ w.Touches r.block (r.byteIndex + i)
  other : ∀ R r, x.Is R r → r.isRead = true → R ∉ x.readsBytesFrom R

/-- spec 010 FR12 (§29.6.2): "A candidate execution always admits a reads-bytes-from function." It does when each byte that an event reads was written by another one, as it is in every run: the block of the byte
begins with an ~init~ event for it (§6.2.9.2 CreateSharedByteDataBlock). -/
theorem admits_readsBytesFrom (x : CandidateExecution) (host : Relation Event)
    (written : ∀ R r, x.Is R r → r.isRead = true → ∀ i, i < r.elementSize → ∃ W, W ≠ R ∧ ∃ w, x.Is W w ∧ w.isWrite = true ∧ w.Touches r.block (r.byteIndex + i)) :
    ∃ readsBytesFrom, HasReadsBytesFrom { x with readsBytesFrom, hostSynchronizesWith := host } := by
  classical
  let P (R : Event) (i : Nat) (W : Event) : Prop :=
    W ≠ R ∧ ∀ r, x.shared? R = some r → ∃ w, x.Is W w ∧ w.isWrite = true ∧ w.Touches r.block (r.byteIndex + i)
  let f (R : Event) (i : Nat) : Event := if h : ∃ W, P R i W then h.choose else R
  have hf : ∀ R r, x.Is R r → r.isRead = true → ∀ i, i < r.elementSize → P R i (f R i) := by
    intro R r hR hr i hi
    have h : ∃ W, P R i W := by
      obtain ⟨W, hne, w, hw⟩ := written R r hR hr i hi
      refine ⟨W, hne, fun r' hr' => ⟨w, ?_⟩⟩
      cases (hR.2.symm.trans hr')
      exact hw
    show P R i (if h : ∃ W, P R i W then h.choose else R)
    rw [dite_eq_left h]
    exact h.choose_spec
  let from_ (R : Event) : List Event := match x.shared? R with
    | some r => (List.range r.elementSize).map (f R)
    | none => []
  have from_eq : ∀ R r, x.Is R r → from_ R = (List.range r.elementSize).map (f R) := by
    intro R r hR
    show (match x.shared? R with | some r => (List.range r.elementSize).map (f R) | none => []) = _
    rw [hR.2]
  refine ⟨from_, ?_, ?_, ?_⟩
  · intro R r hR _
    show (from_ R).length = _
    rw [from_eq R r hR]; simp
  · intro R r hR hr i W hW
    have hW : (from_ R)[i]? = some W := hW
    rw [from_eq R r hR, List.getElem?_map, Option.map_eq_some_iff] at hW
    obtain ⟨j, hj, rfl⟩ := hW
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hj
    rw [List.length_range] at hi
    rw [List.getElem_range]
    exact (hf R r hR hr i hi).2 r hR.2
  · intro R r hR hr hR'
    have hR' : R ∈ from_ R := hR'
    rw [from_eq R r hR, List.mem_map] at hR'
    obtain ⟨i, hi, h⟩ := hR'
    exact (hf R r hR hr i (List.mem_range.mp hi)).1 h

/-- §29.6.3: "_R_ reads-from _W_ in _execution_ if SharedDataBlockEventSet(_execution_) contains both _R_ and _W_, and reads-bytes-from(_R_) in _execution_ contains _W_." -/
def ReadsFrom : Relation Event := fun R W => R ∈ x.sharedDataBlockEventSet ∧ W ∈ x.sharedDataBlockEventSet ∧ W ∈ x.readsBytesFrom R

/-- A way from one event to another over steps of a Relation. -/
inductive Path (R : Relation Event) : Relation Event where
  | one {E D : Event} (h : R E D) : Path R E D
  | more {E F D : Event} (h : R E F) (rest : Path R F D) : Path R E D

/-- §29.6.4: what "a host-provided strict partial order on host-specific Memory events" satisfies "at least". -/
structure HasHostSynchronizesWith : Prop where
  strictPartialOrder : Relation.StrictPartialOrder x.hostEventSet x.hostSynchronizesWith
  /-- "If _E_ host-synchronizes-with _D_ in _execution_, HostEventSet(_execution_) contains _E_ and _D_." -/
  onHostEvents : ∀ E D, x.hostSynchronizesWith E D → E ∈ x.hostEventSet ∧ D ∈ x.hostEventSet
  /-- "There is no cycle in the union of host-synchronizes-with and is-agent-order-before in _execution_." -/
  noCycle : ∀ E, ¬Path (fun E D => x.hostSynchronizesWith E D ∨ x.IsAgentOrderBefore E D) E E

/-- §29.6.5 synchronizes-with. -/
inductive SynchronizesWith : Relation Event where
  /-- "For events _R_ and _W_, _W_ synchronizes-with _R_ in _execution_ if _R_ reads-from _W_ in _execution_, _R_.[[Order]] is ~seq-cst~, _W_.[[Order]] is ~seq-cst~, and _R_ and _W_ have
  equal memory ranges." -/
  | reads {R W : Event} {r w : SharedDataBlockEvent} (h : x.ReadsFrom R W) (hr : x.Is R r) (hw : x.Is W w) (or : r.order = .seqCst) (ow : w.order = .seqCst)
      (same : r.EqualRanges w) : SynchronizesWith W R
  /-- "For each element _eventsRecord_ of _execution_.[[EventsRecords]] … For events _S_ and _Sw_, _S_ synchronizes-with _Sw_ in _execution_ if
  _eventsRecord_.[[AgentSynchronizesWith]] contains (_S_, _Sw_)." -/
  | agents {S Sw : Event} {eventsRecord : AgentEventsRecord} (h : eventsRecord ∈ x.eventsRecords) (hs : (S, Sw) ∈ eventsRecord.agentSynchronizesWith) : SynchronizesWith S Sw
  /-- "For events _E_ and _D_, _E_ synchronizes-with _D_ in _execution_ if _execution_.[[HostSynchronizesWith]] contains (_E_, _D_)." -/
  | host {E D : Event} (h : x.hostSynchronizesWith E D) : SynchronizesWith E D

/-- §29.6.6 happens-before: "_E_ happens-before _D_ in _execution_ if any of the following conditions are true." -/
inductive HappensBefore : Relation Event where
  | agentOrder {E D : Event} (h : x.IsAgentOrderBefore E D) : HappensBefore E D
  | synchronizes {E D : Event} (h : x.SynchronizesWith E D) : HappensBefore E D
  /-- "SharedDataBlockEventSet(_execution_) contains both _E_ and _D_, _E_.[[Order]] is ~init~, and _E_ and _D_ have overlapping memory ranges." Two equal ranges are not
  overlapping, so that nothing is said here of an access to one byte (docs/spec-issues/memory-model-slips.md). -/
  | init {E D : Event} {e d : SharedDataBlockEvent} (he : x.Is E e) (hd : x.Is D d) (h : e.order = .init) (o : e.OverlappingRanges d) : HappensBefore E D
  /-- "There is an event _F_ such that _E_ happens-before _F_ and _F_ happens-before _D_ in _execution_." -/
  | trans {E F D : Event} (h : HappensBefore E F) (h' : HappensBefore F D) : HappensBefore E D

/-- The conditions of §29.6.6, as one says them of any Relation. -/
def HappensBeforeConditions (R : Relation Event) : Prop :=
  (∀ E D, x.IsAgentOrderBefore E D → R E D) ∧ (∀ E D, x.SynchronizesWith E D → R E D) ∧
    (∀ E D e d, x.Is E e → x.Is D d → e.order = .init → e.OverlappingRanges d → R E D) ∧ ∀ E F D, R E F → R F D → R E D

/-- spec 010 FR12 (§29.6.6): "its happens-before Relation is the least Relation on Memory events that satisfies the following." -/
theorem happensBefore_isLeast : Relation.IsLeast x.HappensBeforeConditions x.HappensBefore where
  satisfies := ⟨fun _ _ => .agentOrder, fun _ _ => .synchronizes, fun _ _ _ _ => .init, fun _ _ _ => .trans⟩
  smallest S h E D hb := by
    induction hb with
    | agentOrder h' => exact h.1 _ _ h'
    | synchronizes h' => exact h.2.1 _ _ h'
    | init he hd hi ho => exact h.2.2.1 _ _ _ _ he hd hi ho
    | trans _ _ i₁ i₂ => exact h.2.2.2 _ _ _ i₁ i₂

/-- The conditions of §29.6.5. -/
def SynchronizesWithConditions (S : Relation Event) : Prop :=
  (∀ R W r w, x.ReadsFrom R W → x.Is R r → x.Is W w → r.order = .seqCst → w.order = .seqCst → r.EqualRanges w → S W R) ∧
    (∀ eventsRecord ∈ x.eventsRecords, ∀ E D, (E, D) ∈ eventsRecord.agentSynchronizesWith → S E D) ∧ ∀ E D, x.hostSynchronizesWith E D → S E D

/-- spec 010 FR12 (§29.6.5): "its synchronizes-with Relation is the least Relation on Memory events that satisfies the following." -/
theorem synchronizesWith_isLeast : Relation.IsLeast x.SynchronizesWithConditions x.SynchronizesWith where
  satisfies := ⟨fun _ _ _ _ => .reads, fun _ h _ _ => .agents h, fun _ _ => .host⟩
  smallest S h E D hs := by
    cases hs with
    | reads hf hr hw or ow same => exact h.1 _ _ _ _ hf hr hw or ow same
    | agents he hs => exact h.2.1 _ he _ _ hs
    | host hh => exact h.2.2 _ _ hh

/-! ## Properties of valid executions (§29.7) -/

/-- §29.7.1: "A candidate execution _execution_ has valid chosen reads if the following algorithm returns *true*": for each read event the element of [[ChosenValues]] whose
[[Event]] field it is has the bytes that ValueOfReadEvent returns for it. -/
def HasValidChosenReads : Prop :=
  ∀ R r, x.Is R r → r.isRead = true → ∃ c ∈ x.chosenValues, c.event = R ∧ (∀ c' ∈ x.chosenValues, c'.event = R → c' = c) ∧ x.ValueOfReadEvent R c.chosenValue

/-- §29.7.2 coherent reads: for each element _W_ of reads-bytes-from(_R_), it is not so that "_R_ happens-before _W_ in _execution_", nor that "there exists a WriteSharedMemory or
ReadModifyWriteSharedMemory event _V_ that has _byteLocation_ in its memory range such that _W_ happens-before _V_ in _execution_ and _V_ happens-before _R_ in _execution_". -/
def HasCoherentReads : Prop :=
  ∀ R r, x.Is R r → r.isRead = true → ∀ i W, (x.readsBytesFrom R)[i]? = some W → ¬x.HappensBefore R W ∧
    ¬∃ V v, x.Is V v ∧ v.isWrite = true ∧ v.Touches r.block (r.byteIndex + i) ∧ x.HappensBefore W V ∧ x.HappensBefore V R

/-- §29.7.3 tear free reads: a read event _R_ whose [[NoTear]] is *true* does not read from two write events _W_ and _V_ whose [[NoTear]] is *true* and whose memory ranges are
equal to its own. "Assert: The remainder of dividing _R_.[[ByteIndex]] by _R_.[[ElementSize]] is 0." -/
def HasTearFreeReads : Prop :=
  ∀ R r, x.Is R r → r.isRead = true → r.noTear = true → r.byteIndex % r.elementSize = 0 ∧
    ∀ W w, x.ReadsFrom R W → x.Is W w → w.noTear = true → r.EqualRanges w →
      ¬∃ V v, x.Is V v ∧ v.EqualRanges w ∧ v.noTear = true ∧ W ≠ V ∧ x.ReadsFrom R V

/-- §29.7.4: "is-memory-order-before is a strict total order of all Memory events in EventSet(_execution_) that satisfies the following." -/
structure IsMemoryOrder (before : Relation Event) : Prop where
  strictTotalOrder : Relation.StrictTotalOrder x.eventSet before
  /-- "For events _E_ and _D_, _E_ is-memory-order-before _D_ in _execution_ if _E_ happens-before _D_ in _execution_." -/
  happensBefore : ∀ E D, x.HappensBefore E D → before E D
  /-- "For events _R_ and _W_ such that _R_ reads-from _W_ in _execution_, there is no WriteSharedMemory or ReadModifyWriteSharedMemory event _V_ in
  SharedDataBlockEventSet(_execution_) such that _V_.[[Order]] is ~seq-cst~, _W_ is-memory-order-before _V_ in _execution_, _V_ is-memory-order-before _R_ in _execution_, and any of the
  following conditions are true": the three that follow, in their order. -/
  noWriteBetween : ∀ R W V r w v, x.ReadsFrom R W → x.Is R r → x.Is W w → x.Is V v → v.isWrite = true → v.order = .seqCst → before W V → before V R →
    ¬(x.SynchronizesWith W R ∧ v.EqualRanges r ∨ x.HappensBefore W R ∧ x.HappensBefore V R ∧ w.order = .seqCst ∧ w.EqualRanges v ∨
      x.HappensBefore W R ∧ x.HappensBefore W V ∧ r.order = .seqCst ∧ v.EqualRanges r)
  /-- "For each WriteSharedMemory or ReadModifyWriteSharedMemory event _W_ in SharedDataBlockEventSet(_execution_), if _W_.[[Order]] is ~seq-cst~, then it is not the case that there is an
  infinite number of ReadSharedMemory or ReadModifyWriteSharedMemory events in SharedDataBlockEventSet(_execution_) with equal memory range that is memory-order before _W_." -/
  finitelyManyReads : ∀ W w, x.Is W w → w.isWrite = true → w.order = .seqCst →
    ∃ all : List Event, ∀ R r, x.Is R r → r.isRead = true → r.EqualRanges w → before R W → R ∈ all

/-- §29.7.4: "A candidate execution has sequentially consistent atomics if it admits an is-memory-order-before Relation." -/
def HasSequentiallyConsistentAtomics : Prop := ∃ before, x.IsMemoryOrder before

/-- §29.7.5: "A candidate execution _execution_ is a valid execution (or simply an execution) if all of the following are true." -/
structure IsValid : Prop where
  /-- Not one of the text's conditions: that `x.readsBytesFrom` is a reads-bytes-from function at all (§29.6.2). -/
  readsBytesFrom : x.HasReadsBytesFrom
  /-- "The host provides a host-synchronizes-with Relation for _execution_." -/
  hostSynchronizesWith : x.HasHostSynchronizesWith
  /-- "_execution_ admits a happens-before Relation that is a strict partial order." -/
  happensBefore : Relation.StrictPartialOrder x.eventSet x.HappensBefore
  validChosenReads : x.HasValidChosenReads
  coherentReads : x.HasCoherentReads
  tearFreeReads : x.HasTearFreeReads
  sequentiallyConsistentAtomics : x.HasSequentiallyConsistentAtomics

/-! ## Races (§29.8 to §29.10) -/

/-- §29.8: "_E_ and _D_ are in a race if the following algorithm returns *true*." Its second step asks whether it is not so that each happens before the other, which is never so in a
valid execution. What is meant, and what is here, is that neither does (docs/spec-issues/races-between-ordered-events.md). -/
def InRace (E D : Event) : Prop :=
  E ≠ D ∧ ¬x.HappensBefore E D ∧ ¬x.HappensBefore D E ∧
    ((∃ e d, x.Is E e ∧ x.Is D d ∧ e.isWrite = true ∧ d.isWrite = true ∧ ¬e.DisjointRanges d) ∨ x.ReadsFrom E D ∨ x.ReadsFrom D E)

/-- §29.9: "If _E_ and _D_ are in a race in _execution_, then: If _E_.[[Order]] is not ~seq-cst~ or _D_.[[Order]] is not ~seq-cst~, then: Return *true*. If _E_ and _D_ have overlapping memory
ranges, then: Return *true*. Return *false*." -/
def InDataRace (E D : Event) : Prop :=
  x.InRace E D ∧ ∃ e d, x.Is E e ∧ x.Is D d ∧ (e.order ≠ .seqCst ∨ d.order ≠ .seqCst ∨ e.OverlappingRanges d)

/-- §29.10: "An execution _execution_ is data race free if there are no two events in SharedDataBlockEventSet(_execution_) that are in a data race." -/
def IsDataRaceFree : Prop := ∀ E ∈ x.sharedDataBlockEventSet, ∀ D ∈ x.sharedDataBlockEventSet, ¬x.InDataRace E D

/-- §29.10: "sequential consistency of all events": there is one order of all events that agrees with the order in each agent, and a read takes each of its bytes from the last write of that
byte before it. -/
def IsSequentiallyConsistent : Prop :=
  ∃ before : Relation Event, Relation.StrictTotalOrder x.eventSet before ∧ (∀ E D, x.IsAgentOrderBefore E D → before E D) ∧
    ∀ R r, x.Is R r → r.isRead = true → ∀ i W, (x.readsBytesFrom R)[i]? = some W → before W R ∧
      ¬∃ V v, x.Is V v ∧ v.isWrite = true ∧ v.Touches r.block (r.byteIndex + i) ∧ before W V ∧ before V R

end Execution

/-- §29.10: "A program is data race free if all its executions are data race free." -/
def ProgramIsDataRaceFree (executions : SetOf Execution) : Prop := ∀ x ∈ executions, x.IsValid → x.IsDataRaceFree

/-! ## What the chapter says about all programs

Two sentences are claims and no definitions. Here is what they say. Neither is proved yet, of the model or of a run. -/

/-- §29.7.5: "All programs have at least one valid execution." -/
def ProgramsHaveValidExecutions {Program : Type} (executionsOf : Program → SetOf Execution) : Prop := ∀ P, ∃ x ∈ executionsOf P, x.IsValid

/-- §29.10: "The memory model guarantees sequential consistency of all events for data race free programs." -/
def GuaranteesSequentialConsistency {Program : Type} (executionsOf : Program → SetOf Execution) : Prop :=
  ∀ P, ProgramIsDataRaceFree (executionsOf P) → ∀ x ∈ executionsOf P, x.IsValid → x.IsSequentiallyConsistent

end Ecma.MemoryModel

import Ecma.MemoryModel

/-!
# The memory model refuses what §29 refuses

`Ecma.MemoryModel` says what an execution is. Here are small executions of two agents: some that keep a condition of §29.7, and beside each one that breaks it. All events are about byte 0 of
one block. The events 0, 1, … of an execution are the elements of a list, and each agent has some of them, in its order.
-/

namespace EcmaEngine.MemoryModelTest

open Ecma Ecma.MemoryModel

/-- A write of a byte, and a read of one or more bytes. -/
def write (order : Order) (byte : Nat) (index : Nat := 0) (block : Nat := 0) : MemoryEvent :=
  .shared { access := .write, order, noTear := true, block, byteIndex := index, elementSize := 1, payload := [byte] }
def read (order : Order) (size : Nat := 1) : MemoryEvent := .shared { access := .read, order, noTear := true, block := 0, byteIndex := 0, elementSize := size }

/-- An execution whose reads read their bytes from the writes that `reads` has beside them, and choose the bytes that `chosen` has. -/
def execution (events : List MemoryEvent) (agents : List (List Event)) (reads : List (Event × List Event)) (chosen : List (Event × List Nat)) : Execution where
  eventsRecords := agents.zipIdx.map fun (l, a) => { agentSignifier := a, eventList := l, agentSynchronizesWith := [] }
  chosenValues := chosen.map fun (R, bytes) => { event := R, chosenValue := bytes }
  what E := events[E]?.getD .host
  readsBytesFrom R := (reads.lookup R).getD []
  hostSynchronizesWith := fun _ _ => False

/-! ## The value of a read (§29.5.4, §29.5.5) -/

/-- Agent 0 writes the byte 7, and agent 1 reads it. -/
def message (order : Order) (bytes : List Nat) : Execution := execution [write order 7, read order] [[0], [1]] [(1, [0])] [(1, bytes)]

/-- spec 010 FR12 (§29.5.5): a read gives the byte of the write that it reads from, … -/
theorem reads_what_was_written : (message .seqCst [7]).ValueOfReadEvent 1 [7] :=
  .intro (r := { access := .read, order := .seqCst, noTear := true, block := 0, byteIndex := 0, elementSize := 1 }) rfl rfl
    (.write (w := { access := .write, order := .seqCst, noTear := true, block := 0, byteIndex := 0, elementSize := 1, payload := [7] }) rfl rfl (by constructor <;> decide) rfl (.done _))

/-- … and no other one: spec 005 FR13. -/
theorem reads_nothing_else (bytes : List Nat) {chosen : List Nat} (h : (message .seqCst chosen).ValueOfReadEvent 1 bytes) : bytes = [7] := by
  cases h with
  | intro h hl c =>
    cases h
    cases c with
    | write h _ _ hb rest => cases h; cases rest; cases hb; rfl
    | modify h hw => cases h; cases hw

/-! ## Order (§29.6) -/

/-- The fields of the write and the read of `message`. -/
abbrev written (order : Order) (byte : Nat := 7) : SharedDataBlockEvent :=
  { access := .write, order, noTear := true, block := 0, byteIndex := 0, elementSize := 1, payload := [byte] }
abbrev reading (order : Order) : SharedDataBlockEvent := { access := .read, order, noTear := true, block := 0, byteIndex := 0, elementSize := 1 }

/-- The events of an execution are those of its agents. -/
theorem mem_eventSet (x : CandidateExecution) (E : Event) : E ∈ x.eventSet ↔ ∃ aer ∈ x.eventsRecords, E ∈ aer.eventList := by
  have adds : ∀ (l : List Event) (s : SetOf Event), (E ∈ l.foldl .add s) ↔ (E ∈ s ∨ E ∈ l) := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons e l ih => intro s; rw [List.foldl_cons, ih, List.mem_cons, ← or_assoc]; exact Iff.rfl
  have all : ∀ (rs : List AgentEventsRecord) (s : SetOf Event),
      (E ∈ rs.foldl (fun events aer => aer.eventList.foldl .add events) s) ↔ (E ∈ s ∨ ∃ aer ∈ rs, E ∈ aer.eventList) := by
    intro rs
    induction rs with
    | nil => intro s; simp
    | cons r rs ih => intro s; rw [List.foldl_cons, ih, adds]; simp [or_assoc]
  exact (all x.eventsRecords .empty).trans ⟨fun h => h.resolve_left id, .inr⟩

/-- What an event of an execution is, when an agent has it. -/
theorem is_of {x : CandidateExecution} {E : Event} {e : SharedDataBlockEvent} (aer : AgentEventsRecord) (h : aer ∈ x.eventsRecords) (hE : E ∈ aer.eventList)
    (hs : x.shared? E = some e) : x.Is E e := ⟨⟨(mem_eventSet x E).mpr ⟨aer, h, hE⟩, by rw [hs]; rfl⟩, hs⟩

theorem writer_is (order : Order) (bytes : List Nat) : (message order bytes).Is 0 (written order) := is_of ⟨0, [0], []⟩ (.head _) (.head _) rfl
theorem reader_is (order : Order) (bytes : List Nat) : (message order bytes).Is 1 (reading order) := is_of ⟨1, [1], []⟩ (.tail _ (.head _)) (.head _) rfl

theorem reads_from (order : Order) (bytes : List Nat) : (message order bytes).ReadsFrom 1 0 :=
  ⟨(reader_is order bytes).1, (writer_is order bytes).1, .head _⟩

/-- spec 010 FR12 (§29.6.5): what an atomic write wrote reaches the agent that reads it atomically, and a plain access orders nothing: spec 005 FR13. -/
theorem atomics_synchronize : (message .seqCst [7]).SynchronizesWith 0 1 ∧ ∀ E D, ¬(message .unordered [7]).SynchronizesWith E D := by
  refine ⟨.reads (reads_from _ _) (reader_is _ _) (writer_is _ _) rfl rfl ⟨rfl, rfl, rfl⟩, fun E D h => ?_⟩
  have plain : ∀ (R : Event) (r : SharedDataBlockEvent), (message .unordered [7]).shared? R = some r → r.order ≠ .seqCst
    | 0, _, h | 1, _, h => by cases h; decide
    | _ + 2, _, h => by cases h
  cases h with
  | reads hf hr hw or ow => exact plain _ _ hr.2 or
  | agents he hs => simp [message, execution] at he; rcases he with rfl | rfl <;> cases hs
  | host h => exact h

/-! ## What an execution must be (§29.7) -/

/-- spec 010 FR12, spec 005 FR13 (§29.7.1): the read has to choose the bytes that it reads. -/
theorem chosen_reads : (message .seqCst [7]).HasValidChosenReads ∧ ¬(message .seqCst [8]).HasValidChosenReads := by
  constructor
  · intro R r hR hr
    match R, hR.2 with
    | 0, h => cases h; cases hr
    | 1, h => cases h; exact ⟨_, .head _, rfl, fun c hc _ => by simpa [message, execution] using hc, reads_what_was_written⟩
    | _ + 2, h => cases h
  · intro h
    obtain ⟨c, hc, _, _, hv⟩ := h 1 _ (reader_is _ _) rfl
    simp only [message, execution, List.map_cons, List.map_nil, List.mem_singleton] at hc
    subst hc
    cases reads_nothing_else _ hv

/-- Agent 0 writes 7 and then 8, both atomically, lets agent 1 know with a third write, which that one reads, and agent 1 then reads byte 0 from the write `W`. -/
def later (W : Event) : Execution := execution [write .seqCst 7, write .seqCst 8, write .seqCst 1 1, .shared { reading .seqCst with byteIndex := 1 }, read .unordered]
  [[0, 1, 2], [3, 4]] [(3, [2]), (4, [W])] [(3, [1]), (4, [7 + W])]

/-- Which event of `later` happens before which: agent 0's in their order, then agent 1's. -/
theorem later_order (W : Event) {E D : Event} (h : (later W).HappensBefore E D) : E < D ∧ D < 5 := by
  have read₃ : ∀ (R V : Event) (r : SharedDataBlockEvent), (later W).shared? R = some r → r.order = .seqCst → V ∈ (later W).readsBytesFrom R → R = 3 ∧ V = 2
    | 0, _, _, _, _, hv | 1, _, _, _, _, hv | 2, _, _, _, _, hv => by simp [later, execution, List.lookup] at hv
    | 3, _, _, _, _, hv => by simpa [later, execution, List.lookup] using hv
    | 4, _, _, h, ho, _ => by cases h; cases ho
    | _ + 5, _, _, h, _, _ => by cases h
  have noInit : ∀ (E : Event) (e : SharedDataBlockEvent), (later W).shared? E = some e → e.order ≠ .init
    | 0, _, h | 1, _, h | 2, _, h | 3, _, h | 4, _, h => by cases h; decide
    | _ + 5, _, h => by cases h
  induction h with
  | agentOrder h =>
    obtain ⟨aer, ha, _, _, i, j, hij, hi, hj⟩ := h
    simp only [later, execution, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · match i, j with
      | 0, 1 | 0, 2 | 1, 2 => cases hi; cases hj; decide
      | _, 0 => cases hij
      | 1, 1 | 2, 2 | 2, 1 => omega
      | _, _ + 3 => cases hj
      | _ + 3, 1 | _ + 3, 2 => omega
    · match i, j with
      | 0, 1 => cases hi; cases hj; decide
      | _, 0 => cases hij
      | _ + 1, 1 => omega
      | _, _ + 2 => cases hj
  | synchronizes h =>
    cases h with
    | reads hf hr hw or ow same =>
      obtain ⟨rfl, rfl⟩ := read₃ _ _ _ hr.2 or hf.2.2
      decide
    | agents he hs =>
      simp only [later, execution, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> cases hs
    | host h => exact h.elim
  | init he _ hi => exact absurd hi (noInit _ _ he.2)
  | trans _ _ h₁ h₂ => exact ⟨Nat.lt_trans h₁.1 h₂.1, h₂.2⟩

theorem later_goes (W : Event) : (later W).HappensBefore 0 1 ∧ (later W).HappensBefore 1 4 := by
  have in₀ : (⟨0, [0, 1, 2], []⟩ : AgentEventsRecord) ∈ (later W).eventsRecords := .head _
  have in₁ : (⟨1, [3, 4], []⟩ : AgentEventsRecord) ∈ (later W).eventsRecords := .tail _ (.head _)
  have h₁₂ : (later W).HappensBefore 1 2 := .agentOrder ⟨_, in₀, by decide, by decide, 1, 2, by decide, rfl, rfl⟩
  have h₂₃ : (later W).HappensBefore 2 3 := .synchronizes (.reads
    ⟨(is_of (e := { reading .seqCst with byteIndex := 1 }) _ in₁ (by decide) rfl).1, (is_of (e := { written .seqCst 1 with byteIndex := 1 }) _ in₀ (by decide) rfl).1, .head _⟩
    (is_of _ in₁ (by decide) rfl) (is_of _ in₀ (by decide) rfl) rfl rfl ⟨rfl, rfl, rfl⟩)
  exact ⟨.agentOrder ⟨_, in₀, by decide, by decide, 0, 1, by decide, rfl, rfl⟩,
    .trans h₁₂ (.trans h₂₃ (.agentOrder ⟨_, in₁, by decide, by decide, 0, 1, by decide, rfl, rfl⟩))⟩

/-- spec 010 FR12, spec 005 FR13 (§29.7.2): a read that happens after both writes reads from the last one, and not from the one before it. -/
theorem coherent_reads : (later 1).HasCoherentReads ∧ ¬(later 0).HasCoherentReads := by
  constructor
  · intro R r hR hr i W hW
    match R, hR.2 with
    | 0, h | 1, h | 2, h => cases h; cases hr
    | 3, h =>
      cases h
      match i with
      | 0 =>
        cases hW
        refine ⟨fun h => absurd (later_order 1 h).1 (by decide), ?_⟩
        rintro ⟨V, v, _, _, _, h₁, h₂⟩
        exact absurd (later_order 1 h₂).1 (Nat.not_lt.mpr (later_order 1 h₁).1)
      | _ + 1 => cases hW
    | 4, h =>
      cases h
      match i with
      | 0 =>
        cases hW
        refine ⟨fun h => absurd (later_order 1 h).1 (by decide), ?_⟩
        rintro ⟨V, v, hv, hw, ht, h₁, h₂⟩
        match V, hv.2, (later_order 1 h₁).1, (later_order 1 h₂).1 with
        | 0, _, h, _ | 1, _, h, _ => exact absurd h (by decide)
        | 2, hv, _, _ => cases hv; exact absurd ht.2.1 (by decide)
        | 3, hv, _, _ => cases hv; cases hw
        | _ + 4, _, _, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 4 _))
      | _ + 1 => cases hW
    | _ + 5, h => cases h
  · intro h
    exact (h 4 (reading .unordered) (is_of ⟨1, [3, 4], []⟩ (.tail _ (.head _)) (by decide) rfl) rfl 0 0 rfl).2
      ⟨1, written .seqCst 8, is_of ⟨0, [0, 1, 2], []⟩ (.head _) (by decide) rfl, rfl, ⟨rfl, by constructor <;> decide⟩, (later_goes 0).1, (later_goes 0).2⟩

/-! ## Races (§29.8 to §29.10) -/

/-- Nothing happens before anything in a message that is not atomic. -/
theorem plain_order {E D : Event} (h : (message .unordered [7]).HappensBefore E D) : False := by
  have noInit : ∀ (E : Event) (e : SharedDataBlockEvent), (message .unordered [7]).shared? E = some e → e.order ≠ .init
    | 0, _, h | 1, _, h => by cases h; decide
    | _ + 2, _, h => by cases h
  induction h with
  | agentOrder h =>
    obtain ⟨aer, ha, _, _, i, j, hij, hi, hj⟩ := h
    simp only [message, execution, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> match j with
      | 0 => cases hij
      | _ + 1 => cases hj
  | synchronizes h => exact atomics_synchronize.2 _ _ h
  | init he _ hi => exact noInit _ _ he.2 hi
  | trans _ _ h₁ _ => exact h₁

/-- spec 010 FR12, spec 005 FR13 (§29.8, §29.9, §29.10): a plain write and a plain read of it by another agent are in a data race, and an atomic pair is in none. -/
theorem races : (message .unordered [7]).InDataRace 0 1 ∧ ¬(message .unordered [7]).IsDataRaceFree ∧ ¬(message .seqCst [7]).InDataRace 0 1 := by
  have race : (message .unordered [7]).InDataRace 0 1 :=
    ⟨⟨by decide, plain_order, plain_order, .inr (.inr (reads_from _ _))⟩, _, _, writer_is _ _, reader_is _ _, .inl (by decide)⟩
  exact ⟨race, fun h => h 0 (writer_is _ _).1 1 (reader_is _ _).1 race, fun h => h.1.2.1 (.synchronizes atomics_synchronize.1)⟩

end EcmaEngine.MemoryModelTest

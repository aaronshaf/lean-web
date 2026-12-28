import Ecma.Machine.Prim.Basic

/-!
# Memory that agents share

The memory model (§29) says which bytes the reads of an execution can find. In a program without data races they are easy to
say: "The memory model guarantees sequential consistency of all events for data race free programs" (§29.10). The writes of a
run take effect one after the other, in the order of its steps, and a read finds the last one. That is what a Shared Data Block
does here. A program with a data race has other executions too, so the run stops where two events are in one, and says so.

An event is before another when happens-before says so (§29.6.6): in the order of its agent, or because the later one, or one
before it, read what the earlier one wrote and both are ~seq-cst~, or because the host says so. To know it, an agent counts how
many events of each agent are before what it does next (`seen`). An event keeps that count and its own place among the events of
its agent, and each byte of a block keeps the events that wrote it last.
-/

namespace Ecma.Machine.Memory

open Prim (nat natsOf)

/-! ## Before and after -/

/-- What an event says about its place, and what it touches. -/
structure Access where
  /-- The agent, by the position of its Agent Events Record in the candidate execution. -/
  agent : Nat
  /-- How many events of its agent are before it. -/
  position : Nat
  /-- How many events of each agent are before it, by the agent; nothing at the end of the list stands for 0. -/
  seen : List Nat
  isSeqCst : Bool
  /-- Its memory range. -/
  start : Nat
  size : Nat

/-- A number of a list, where 0 stands for what is not there. -/
def count : List Nat → Nat → Nat
  | [], _ => 0
  | n :: _, 0 => n
  | _ :: ns, i + 1 => count ns i

/-- The greater of two numbers, each by each. -/
def join : List Nat → List Nat → List Nat
  | [], ms => ms
  | ns, [] => ns
  | n :: ns, m :: ms => (match Nat.ble n m with | true => m | false => n) :: join ns ms

/-- Nothing but the first `n` events of an agent. -/
def only : (agent n : Nat) → List Nat
  | 0, n => [n]
  | a + 1, n => 0 :: only a n

/-- Everything that is before an event, and the event. -/
def Access.past (e : Access) : List Nat := join e.seen (only e.agent (e.position + 1))

/-- Whether an event is before what an agent does next, when that agent has seen so many events of each one. -/
def Access.isBefore (e : Access) (agent : Nat) (seen : List Nat) : Bool :=
  Nat.beq e.agent agent || Nat.blt e.position (count seen e.agent)

/-- "both have equal memory ranges" -/
def Access.sameRange (e d : Access) : Bool := Nat.beq e.start d.start && Nat.beq e.size d.size

/-- Whether two events of which neither is before the other are in a data race, where one is a write of a byte and the other
writes that byte too or reads it from there (§29.8, §29.9): "If _E_.[[Order]] is not ~seq-cst~ or _D_.[[Order]] is not ~seq-cst~"
or "If _E_ and _D_ have overlapping memory ranges", which says that the ranges are not equal. -/
def Access.races (e d : Access) : Bool := !(e.isSeqCst && d.isSeqCst && e.sameRange d)

/-- What an agent has seen after it read a byte that `w` wrote last, or *none* for a data race. "_W_ synchronizes-with _R_ … if _R_
reads-from _W_ …, _R_.[[Order]] is ~seq-cst~, _W_.[[Order]] is ~seq-cst~, and _R_ and _W_ have equal memory ranges" (§29.6.5). -/
def readFrom (e w : Access) (seen : List Nat) : Option (List Nat) :=
  match w.isBefore e.agent seen, e.races w with
  | true, _ => some seen
  | false, false => some (join seen w.past)
  | false, true => none

theorem count_join : ∀ (ns ms : List Nat) (i : Nat), count (join ns ms) i = max (count ns i) (count ms i)
  | [], ms, i => by simp [join, count]
  | n :: ns, [], i => by simp [join, count]
  | n :: ns, m :: ms, 0 => by
    simp only [join, count]
    cases h : Nat.ble n m
    · have : ¬n ≤ m := fun hle => by simp [Nat.ble_eq.mpr hle] at h
      simp only []
      omega
    · have := Nat.le_of_ble_eq_true h
      simp only []
      omega
  | n :: ns, m :: ms, i + 1 => by simp only [join, count, count_join ns ms i]

theorem count_only : ∀ (a n i : Nat), count (only a n) i = if i = a then n else 0
  | 0, n, 0 => by simp [only, count]
  | 0, n, i + 1 => by simp [only, count]
  | a + 1, n, 0 => by simp [only, count]
  | a + 1, n, i + 1 => by simp [only, count, count_only a n i]

/-- spec 013 FR6 (§29.6.6): an event that an agent read from is before what the agent does next, and so is everything that was
before that already. -/
theorem isBefore_readFrom {e w : Access} {seen seen' : List Nat} (h : readFrom e w seen = some seen') :
    w.isBefore e.agent seen' = true ∧ ∀ d : Access, d.isBefore e.agent seen = true → d.isBefore e.agent seen' = true := by
  unfold readFrom at h
  cases hb : w.isBefore e.agent seen <;> cases hr : e.races w <;> simp only [hb, hr, Option.some.injEq, reduceCtorEq] at h <;>
    subst h
  · constructor
    · simp only [Access.isBefore, Access.past, count_join, count_only, ite_true, Bool.or_eq_true, Nat.blt_eq]
      right; omega
    · intro d hd
      simp only [Access.isBefore, count_join, Bool.or_eq_true, Nat.blt_eq] at hd ⊢
      rcases hd with hd | hd
      · exact .inl hd
      · right; omega
  · exact ⟨hb, fun _ hd => hd⟩
  · exact ⟨hb, fun _ hd => hd⟩

/-- spec 013 FR6 (§29.6.6): what is before an event that an agent read from in a way that synchronizes is before what the agent
does next: happens-before goes on from one agent to the other. -/
theorem isBefore_past {e w : Access} {seen : List Nat} (hr : e.races w = false) (hb : w.isBefore e.agent seen = false)
    (d : Access) (hd : d.position < count w.seen d.agent) :
    ∃ seen', readFrom e w seen = some seen' ∧ d.isBefore e.agent seen' = true := by
  refine ⟨join seen w.past, by simp only [readFrom, hb, hr], ?_⟩
  simp only [Access.isBefore, Access.past, count_join, Bool.or_eq_true, Nat.blt_eq]
  right; omega

/-- spec 013 FR6: an agent alone has no data races. -/
theorem readFrom_own {e w : Access} (h : w.agent = e.agent) (seen : List Nat) : readFrom e w seen = some seen := by
  simp [readFrom, Access.isBefore, h]

/-! ## Events in the store

What the standard's Records have no field for is in fields of its own: an Agent Events Record has the [[Index]] of its agent and
what the agent has [[Seen]], an event the same two and its [[Position]], and a Shared Data Block the [[Writes]] of each byte, the
last one first. -/

variable {M : Model}

/-- A list of numbers as the value of such a field. -/
def seenVal (ns : List Nat) : Value M := .rest (ns.map nat)

def seenOf : Value M → List Nat
  | .rest vs => (natsOf vs).getD []
  | _ => []

def natOf : Value M → Nat
  | .math (.int (.ofNat n)) => n
  | _ => 0

/-- What an event says. -/
def accessOf (σ : M.Store) (e : Ref) : Access where
  agent := natOf (M.field σ e n%"Index")
  position := natOf (M.field σ e n%"Position")
  seen := seenOf (M.field σ e n%"Seen")
  isSeqCst := match M.field σ e n%"Order" with
    | .enum o => Nat.beq o n%"seq-cst"
    | _ => false
  start := natOf (M.field σ e n%"ByteIndex")
  size := natOf (M.field σ e n%"ElementSize")

/-- The events that wrote a byte last: the last one, and those that are not before it. -/
def writesOf (σ : M.Store) (writes : Ref) (i : Nat) : List (Value M) :=
  match M.elem σ writes i with
  | some (.rest es) => es
  | _ => []

/-- What an agent has seen after it read `n` bytes from index `i` on; *none* for a data race. A byte that nobody wrote has its
first value, and "_E_.[[Order]] is ~init~" is enough for that to be before everything else (§29.6.6). -/
def readBytes (σ : M.Store) (writes : Ref) (e : Access) : (n i : Nat) → (seen : List Nat) → Option (List Nat)
  | 0, _, seen => some seen
  | n + 1, i, seen => match writesOf σ writes i with
    | .record w :: _ => match readFrom e (accessOf σ w) seen with
      | some seen => readBytes σ writes e n (i + 1) seen
      | none => none
    | _ => readBytes σ writes e n (i + 1) seen

/-- Those of the last writes of a byte that are not before a new one; *none* for a data race. -/
def stillLast (σ : M.Store) (e : Access) (seen : List Nat) : List (Value M) → Option (List (Value M))
  | .record w :: ws => match (accessOf σ w).isBefore e.agent seen, e.races (accessOf σ w), stillLast σ e seen ws with
    | true, _, rest => rest
    | false, false, some rest => some (.record w :: rest)
    | _, _, _ => none
  | _ => some []

/-- The store after the event at `r` wrote `n` bytes from index `i` on; *none* for a data race. -/
def writeBytes (r : Ref) (writes : Ref) (e : Access) (seen : List Nat) : (n i : Nat) → M.Store → Option M.Store
  | 0, _, σ => some σ
  | n + 1, i, σ => match stillLast σ e seen (writesOf σ writes i) with
    | some ws => writeBytes r writes e seen n (i + 1) (M.setElem σ writes i (.rest (.record r :: ws)))
    | none => none

/-- The store after the elements from index `i` on are the given ones. -/
def storeElems (r : Ref) : (i : Nat) → List (Value M) → M.Store → M.Store
  | _, [], σ => σ
  | i, v :: vs, σ => storeElems r (i + 1) vs (M.setElem σ r i v)

/-- Whether an event reads, and whether it writes. -/
def kindOf (σ : M.Store) (e : Ref) : Bool × Bool :=
  match M.kind σ e with
  | some k => (Nat.beq k n%"ReadSharedMemory" || Nat.beq k n%"ReadModifyWriteSharedMemory",
      Nat.beq k n%"WriteSharedMemory" || Nat.beq k n%"ReadModifyWriteSharedMemory")
  | none => (false, false)

/-- Adds an event to the events of an agent, `events`, which is the [[EventList]] of its Agent Events Record. A write takes effect at
once; what a read-modify-write event writes comes later, from its [[ModifyOp]]. -/
def add (record events e : Ref) (σ : M.Store) : Except Fault M.Store :=
  let seen := seenOf (M.field σ record n%"Seen")
  let σ := M.setField σ e n%"Index" (M.field σ record n%"Index")
  let σ := M.setField σ e n%"Position" (nat (M.length σ events))
  let σ := M.push σ events (.record e)
  let access := accessOf σ e
  let finish (seen : List Nat) (σ : M.Store) : M.Store :=
    M.setField (M.setField σ e n%"Seen" (seenVal seen)) record n%"Seen" (seenVal seen)
  match kindOf σ e, M.field σ e n%"Block" with
  | (reads, writes), .record block => match M.field σ block n%"Writes" with
    | .list ws =>
      match Nat.ble (access.start + access.size) (M.length σ block), (match reads with
        | true => readBytes σ ws access access.size access.start seen
        | false => some seen) with
      | false, _ => .error (.stuck n%"block index")
      | _, none => .error (.unsupported n%"data race")
      | true, some seen => match writes with
        | false => .ok (finish seen σ)
        | true => match writeBytes e ws access seen access.size access.start σ, M.field σ e n%"Payload", reads with
          | some σ, .list payload, false => .ok (finish seen (storeElems block access.start (M.elems σ payload) σ))
          | some σ, _, true => .ok (finish seen σ)
          | none, _, _ => .error (.unsupported n%"data race")
          | _, _, _ => .error (.stuck n%"Payload")
    | _ => .error (.stuck n%"Writes")
  -- an event that synchronizes
  | _, _ => .ok (finish seen σ)

/-- What the agent of an Agent Events Record has done and seen up to now. -/
def past (σ : M.Store) (record : Ref) : List Nat :=
  let events := match M.field σ record n%"EventList" with
    | .list r => M.length σ r
    | _ => 0
  join (seenOf (M.field σ record n%"Seen")) (only (natOf (M.field σ record n%"Index")) events)

/-- Lets everything in `before` happen before what the agent does next: "_E_ host-synchronizes-with _D_ in _execution_ implies _E_
happens-before _D_ in _execution_" (§29.6.4). -/
def follow (record : Ref) (before : List Nat) (σ : M.Store) : M.Store :=
  M.setField σ record n%"Seen" (seenVal (join (seenOf (M.field σ record n%"Seen")) before))

end Ecma.Machine.Memory

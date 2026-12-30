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
its agent, and each byte of a block keeps the event that wrote it last and those older writes that a later event can be in a data race with although
it is in none with the last one (`Access.standsFor`).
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

/-- "_R_ and _W_ have equal memory ranges" (§29.6.5), for two events of one block. -/
def Access.sameRange (e d : Access) : Bool := Nat.beq e.start d.start && Nat.beq e.size d.size

/-- Whether two events of which neither is before the other are in a data race, where one is a write of a byte and the other
writes that byte too or reads it from there (§29.8, §29.9): "If _E_.[[Order]] is not ~seq-cst~ or _D_.[[Order]] is not ~seq-cst~"
or "If _E_ and _D_ have overlapping memory ranges", which says that the ranges are not equal. -/
def Access.races (e d : Access) : Bool := !(e.isSeqCst && d.isSeqCst && e.sameRange d)

/-- Whether a new write `e` can stand for an older write `w` of the same byte that is before it. What races with `w` later on is not after `w`, so it is not after `e`
either; but it need not be in a data race with `e`, when `e` is ~seq-cst~ and `w` is not, or has another range. -/
def Access.standsFor (e w : Access) : Bool := !(e.isSeqCst && e.races w)

/-- spec 013 FR6 (§29.9): that is so exactly when everything that is in a data race with the older write, by their orders and ranges, is in one with the new write too. -/
theorem Access.standsFor_iff (e w : Access) : e.standsFor w = true ↔ ∀ d : Access, d.races w = true → d.races e = true := by
  constructor
  · intro h d
    simp only [standsFor, races, sameRange, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, Nat.beq_eq] at h ⊢
    rcases h with h | ⟨⟨_, hw⟩, hs, hz⟩
    · exact fun _ => .inl (.inr h)
    · rw [hs, hz]; rintro ((h | h) | h)
      · exact .inl (.inl h)
      · rw [hw] at h; cases h
      · exact .inr h
  · intro h
    cases hr : e.races w with
    | false => simp [standsFor, hr]
    | true =>
      have he : e.isSeqCst = false := by simpa [races, sameRange] using h e hr
      simp [standsFor, he]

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

/-- The events that wrote a byte and that a later one can still be in a data race with, the last one first. -/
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

/-- Those writes of a byte that a new one doesn't stand for; *none* for a data race. -/
def stillLast (σ : M.Store) (e : Access) (seen : List Nat) : List (Value M) → Option (List (Value M))
  | .record w :: ws => match (accessOf σ w).isBefore e.agent seen, e.races (accessOf σ w), e.standsFor (accessOf σ w), stillLast σ e seen ws with
    | true, _, true, rest => rest
    | true, _, false, some rest | false, false, _, some rest => some (.record w :: rest)
    | _, _, _, _ => none
  | _ => some []

/-! ### No race is lost -/

/-- `stillLast` on what the events say, where `e` has seen what it keeps. -/
def keep (e : Access) : List Access → Option (List Access)
  | [] => some []
  | w :: ws => match w.isBefore e.agent e.seen, e.races w, e.standsFor w, keep e ws with
    | true, _, true, rest => rest
    | true, _, false, some rest | false, false, _, some rest => some (w :: rest)
    | _, _, _, _ => none

theorem stillLast_spec (σ : M.Store) (e : Access) : ∀ rs : List Ref, match keep e (rs.map (accessOf σ)) with
    | none => stillLast σ e e.seen (rs.map fun r => .record r) = none
    | some ks => ∃ rs' : List Ref, stillLast σ e e.seen (rs.map fun r => .record r) = some (rs'.map fun r => .record r) ∧ rs'.map (accessOf σ) = ks
  | [] => ⟨[], rfl, rfl⟩
  | r :: rs => by
    have ih := stillLast_spec σ e rs
    simp only [List.map_cons, keep, stillLast]
    cases hk : keep e (rs.map (accessOf σ)) with
    | none =>
      rw [hk] at ih; rw [ih]
      cases (accessOf σ r).isBefore e.agent e.seen <;> cases e.races (accessOf σ r) <;> cases e.standsFor (accessOf σ r) <;> rfl
    | some ks =>
      rw [hk] at ih; obtain ⟨rs', h, hm⟩ := ih; rw [h]
      cases (accessOf σ r).isBefore e.agent e.seen <;> cases e.races (accessOf σ r) <;> cases e.standsFor (accessOf σ r) <;>
        first | rfl | exact ⟨rs', rfl, hm⟩ | exact ⟨r :: rs', rfl, by rw [List.map_cons, hm]⟩

theorem keep_none (e : Access) : ∀ ks : List Access, keep e ks = none ↔ ∃ k ∈ ks, k.isBefore e.agent e.seen = false ∧ e.races k = true
  | [] => by simp [keep]
  | k :: ks => by
    have ih := keep_none e ks
    simp only [keep, List.mem_cons, exists_eq_or_imp, ← ih]
    cases k.isBefore e.agent e.seen <;> cases e.races k <;> cases e.standsFor k <;> cases keep e ks <;> simp

theorem mem_keep (e : Access) : ∀ (ks ks' : List Access), keep e ks = some ks' →
    ∀ k, k ∈ ks' ↔ k ∈ ks ∧ (k.isBefore e.agent e.seen && e.standsFor k) = false
  | [], ks', h, k => by cases h; simp
  | w :: ws, ks', h, k => by
    have ih := mem_keep e ws
    have drop (hx : (w.isBefore e.agent e.seen && e.standsFor w) = true) (hk : keep e ws = some ks') :
        k ∈ ks' ↔ k ∈ w :: ws ∧ (k.isBefore e.agent e.seen && e.standsFor k) = false := by
      rw [ih _ hk k]
      refine ⟨fun ⟨a, b⟩ => ⟨List.mem_cons_of_mem _ a, b⟩, fun ⟨a, b⟩ => ?_⟩
      rcases List.mem_cons.mp a with rfl | a
      · rw [hx] at b; cases b
      · exact ⟨a, b⟩
    have stay {r : List Access} (hx : (w.isBefore e.agent e.seen && e.standsFor w) = false) (hk : keep e ws = some r) (hr : w :: r = ks') :
        k ∈ ks' ↔ k ∈ w :: ws ∧ (k.isBefore e.agent e.seen && e.standsFor k) = false := by
      subst hr
      rw [List.mem_cons, ih _ hk k, List.mem_cons]
      constructor
      · rintro (rfl | ⟨a, b⟩)
        · exact ⟨.inl rfl, hx⟩
        · exact ⟨.inr a, b⟩
      · rintro ⟨rfl | a, b⟩
        · exact .inl rfl
        · exact .inr ⟨a, b⟩
    simp only [keep] at h
    cases hb : w.isBefore e.agent e.seen <;> cases hr : e.races w <;> cases hs : e.standsFor w <;> cases hk : keep e ws <;>
      simp only [hb, hr, hs, hk, Option.some.injEq, reduceCtorEq] at h <;>
      first
      | exact drop (by rw [hb, hs]; rfl) (hk.trans (congrArg some h))
      | exact stay (by rw [hb, hs]; rfl) hk h

/-- spec 013 FR6: what is kept of a byte stays short. After a write that isn't ~seq-cst~ nothing older is kept, and of the ~seq-cst~ writes before one that is, none with its range.
So there is one of the first kind at most, and for each agent one of the second for each range that has the byte. -/
theorem keep_is_short {e : Access} {ks ks' : List Access} (h : keep e ks = some ks') : (e.isSeqCst = false → ks' = []) ∧
    ∀ k ∈ ks', k.isBefore e.agent e.seen = true → e.isSeqCst = true ∧ (k.isSeqCst = false ∨ e.sameRange k = false) := by
  have hm := mem_keep e ks ks' h
  have hn : ∀ k ∈ ks', k.isBefore e.agent e.seen = true → e.isSeqCst = true ∧ (k.isSeqCst = false ∨ e.sameRange k = false) := fun k hk hb => by
    have hs := ((hm k).mp hk).2
    rw [hb, Bool.true_and] at hs
    simp only [Access.standsFor, Access.races, Bool.not_eq_false', Bool.and_eq_true] at hs
    obtain ⟨he, hr⟩ := hs
    rw [he] at hr
    cases hk : k.isSeqCst <;> cases hrange : e.sameRange k <;> simp_all
  refine ⟨fun he => List.eq_nil_iff_forall_not_mem.mpr fun k hk => ?_, hn⟩
  cases hb : k.isBefore e.agent e.seen with
  | true => have := (hn k hk hb).1; rw [he] at this; cases this
  | false =>
    have := (keep_none e ks).mpr ⟨k, ((hm k).mp hk).1, hb, by simp [Access.races, he]⟩
    rw [h] at this; cases this

/-- What is kept of all writes of a byte: some of them, and for each other one a write that is after it and in a data race with everything that it is in one with. -/
def Covers (ks all : List Access) : Prop := (∀ k ∈ ks, k ∈ all) ∧
  ∀ w ∈ all, ∃ k ∈ ks, w = k ∨ w.isBefore k.agent k.seen = true ∧ ∀ d : Access, d.races w = true → d.races k = true

/-- spec 013 FR6 (§29.8, §29.9): a new write `e` stops the run exactly when it is in a data race with one of all the writes of the byte up to now, not only with one of those that are
kept; and if it isn't, what is kept covers all of them again. `ht` says that happens-before goes on over a write (§29.6.6). -/
theorem finds_every_race {all ks : List Access} {e : Access} (hc : Covers ks all)
    (ht : ∀ w ∈ all, ∀ k ∈ all, w.isBefore k.agent k.seen = true → k.isBefore e.agent e.seen = true → w.isBefore e.agent e.seen = true) :
    (keep e ks = none ↔ ∃ w ∈ all, w.isBefore e.agent e.seen = false ∧ e.races w = true) ∧ ∀ ks', keep e ks = some ks' → Covers (e :: ks') (e :: all) := by
  constructor
  · rw [keep_none]
    constructor
    · rintro ⟨k, hk, h⟩; exact ⟨k, hc.1 k hk, h⟩
    · rintro ⟨w, hw, hb, hr⟩
      obtain ⟨k, hk, rfl | ⟨hwk, hd⟩⟩ := hc.2 w hw
      · exact ⟨w, hk, hb, hr⟩
      · refine ⟨k, hk, ?_, hd e hr⟩
        cases hke : k.isBefore e.agent e.seen with
        | false => rfl
        | true => rw [ht w hw k (hc.1 k hk) hwk hke] at hb; cases hb
  · intro ks' h
    have hm := mem_keep e ks ks' h
    refine ⟨fun k hk => ?_, fun w hw => ?_⟩
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hc.1 k ((hm k).mp hk).1)
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨w, List.mem_cons_self, .inl rfl⟩
      · obtain ⟨k, hk, hwk⟩ := hc.2 w hw
        cases hs : (k.isBefore e.agent e.seen && e.standsFor k) with
        | false => exact ⟨k, List.mem_cons_of_mem _ ((hm k).mpr ⟨hk, hs⟩), hwk⟩
        | true =>
          obtain ⟨hb, hst⟩ := Bool.and_eq_true_iff.mp hs
          have hd := (Access.standsFor_iff e k).mp hst
          refine ⟨e, List.mem_cons_self, .inr ?_⟩
          rcases hwk with rfl | ⟨hwk, hr⟩
          · exact ⟨hb, hd⟩
          · exact ⟨ht w hw k (hc.1 k hk) hwk hb, fun d h => hd d (hr d h)⟩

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

import Host.Interface

/-!
# Agents that wait

What §25.4 asks of an agent cluster: its WaiterList Records, their critical sections, and agents that are suspended until
another agent wakes them or a time comes; and the clock that these times are about. Lowering makes a host-defined operation
of each of those sentences (`Ecma.Lower.Prose`), and an environment with several agents answers with the definitions here.

An operation that has to wait asks for a choice and allows none, so its agent takes no step until something has changed.
-/

namespace Host

open Ecma

/-- Nothing lets the agent go on yet. -/
def Op.wait {M : Model} {State : Type} : Op M State := fun _ _ _ => .choose fun _ => none

/-- What the agents of a cluster need to wait for each other and for a time. -/
structure Waiting where
  /-- “The agent cluster has a store of WaiterList Records; the store is indexed by (_block_, _i_)” (§25.4.2). -/
  lists : List (Ref × Nat × Ref) := []
  /-- The WaiterList Records that have an agent in their critical section, each with the number of the agent. -/
  inside : List (Ref × Nat) := []
  /-- The agents that were woken and have not gone on yet. -/
  woken : List Nat := []
  /-- The latest time that any of them knows, in nanoseconds. -/
  now : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- Where an environment keeps its `Waiting`, and which agent runs. -/
structure Waiting.In (State : Type) where
  get : State → Waiting
  set : State → Waiting → State
  running : State → Nat

namespace Waiting

variable {M : Model} {State : Type} (L : In State)

/-! ## WaiterLists and their critical sections -/

/-- The WaiterList Record for an index in a block, if there is one already. -/
def find (block i : Nat) : List (Ref × Nat × Ref) → Option Ref
  | [] => none
  | (b, j, wl) :: ls => match Nat.beq b block && Nat.beq j i with
    | true => some wl
    | false => find block i ls

/-- `#waiterList ( _block_, _i_ )`: “a lookup in the store of WaiterList Records by (_block_, _i_) will result in the same
WaiterList Record in any agent in the agent cluster” (§25.4.2). A new one has an empty List. -/
def waiterList (block i : Value M) : Op M State := fun _ σ s =>
  match block, i with
  | .record b, .math (.int (.ofNat j)) => match find b j (L.get s).lists with
    | some wl => .value (.record wl) σ s
    | none => match M.alloc σ n%"List" [] with
      | (waiters, σ) => match M.alloc σ n%"WaiterList Record"
          [(n%"Waiters", .list waiters), (n%"MostRecentLeaveEvent", .enum n%"empty")] with
        | (wl, σ) => .value (.record wl) σ (L.set s { L.get s with lists := (b, j, wl) :: (L.get s).lists })
  | _, _ => .stop (.stuck n%"#waiterList" 0 n%"argument types")

/-- The agent in the critical section of a WaiterList Record. -/
def owner? (wl : Ref) : List (Ref × Nat) → Option Nat
  | [] => none
  | (r, k) :: ps => match Nat.beq r wl with
    | true => some k
    | false => owner? wl ps

/-- The critical sections without the one that is left. -/
def leave (wl : Ref) : List (Ref × Nat) → List (Ref × Nat)
  | [] => []
  | (r, k) :: ps => match Nat.beq r wl with
    | true => ps
    | false => (r, k) :: leave wl ps

/-- The agents without `k`. -/
def without (k : Nat) : List Nat → List Nat
  | [] => []
  | j :: js => match Nat.beq j k with
    | true => without k js
    | false => j :: without k js

/-- `#enterCriticalSection ( _WL_ )`: “Wait until no agent is in the critical section for _WL_, then enter the critical section
for _WL_ (without allowing any other agent to enter).” (§25.4.3.6) An agent that was woken is not suspended any more when it
enters, so what is left of that wake-up is over. -/
def enterCriticalSection (WL : Value M) : Op M State := fun step σ s =>
  match WL with
  | .record wl => match owner? wl (L.get s).inside with
    | none => .value unused σ (L.set s { L.get s with
        inside := (wl, L.running s) :: (L.get s).inside, woken := without (L.running s) (L.get s).woken })
    | some _ => Op.wait step σ s
  | _ => .stop (.stuck n%"#enterCriticalSection" 0 n%"argument types")

/-- `#leaveCriticalSection ( _WL_ )`: “Leave the critical section for _WL_.” (§25.4.3.7) -/
def leaveCriticalSection (WL : Value M) : Op M State := fun _ σ s =>
  match WL with
  | .record wl => .value unused σ (L.set s { L.get s with inside := leave wl (L.get s).inside })
  | _ => .stop (.stuck n%"#leaveCriticalSection" 0 n%"argument types")

/-- Whether an agent is in one of these critical sections. -/
def isIn (k : Nat) : List (Ref × Nat) → Bool
  | [] => false
  | (_, j) :: ps => Nat.beq j k || isIn k ps

/-- `#isInCriticalSection ( [ _WL_ ] )`: whether “the surrounding agent is in the critical section for” _WL_, or for any
WaiterList Record (§25.4.3.6, §25.4.3.7). -/
def isInCriticalSection (WL : Option (Value M)) : Op M State := fun _ σ s =>
  match WL with
  | none => .value (.bool (isIn (L.running s) (L.get s).inside)) σ s
  | some (.record wl) => match owner? wl (L.get s).inside with
    | some k => .value (.bool (Nat.beq k (L.running s))) σ s
    | none => .value (.bool false) σ s
  | some _ => .stop (.stuck n%"#isInCriticalSection" 0 n%"argument types")

/-! ## The clock

One clock for all agents. No profile fixes what it says (spec 012 FR8), so each reading is a choice, but none is before one
that an agent knows already. -/

/-- Is this choice a time that comes at `t` or later? -/
def isTimeFrom (t : Nat) : Choice → Bool
  | .now ns => Nat.ble t ns
  | _ => false

/-- The time that a choice is, in nanoseconds. -/
def timeOf : Choice → Nat
  | .now ns => ns
  | _ => 0

/-- Go on at the time `t` or later. The value is made of the time at which the agent goes on. -/
def goOnFrom (t : Nat) (value : Nat → Value M) : Op M State := fun _ σ s =>
  .choose (choose (isTimeFrom (Nat.max t (L.get s).now)) fun ch =>
    (value (timeOf ch), σ, L.set s { L.get s with now := timeOf ch }))

/-- A reading of the clock. -/
def readClock (value : Nat → Value M) : Op M State := goOnFrom L 0 value

/-- `#currentTime ( )`: “the time value (UTC) identifying the current time” (§21.4.2.1), a whole number of milliseconds. -/
def currentTime : Op M State := readClock L fun ns => .num (M.numOf (.int (Nat.div ns 1000000)))

/-- `#currentTimeInNanoseconds ( )`: the current time as nanoseconds since the epoch, for HostSystemUTCEpochNanoseconds (Temporal,
`sec-hostsystemutcepochnanoseconds`). -/
def currentTimeInNanoseconds : Op M State := readClock L fun ns => .math (.int (.ofNat ns))

/-- The first nanosecond that is not before a time in milliseconds; `none` when that time never comes. -/
def nanoseconds : Math → Option Nat
  | .int (.ofNat ms) => some (Nat.mul ms 1000000)
  | .int (.negSucc _) => some 0
  | .frac q _ => some (q * 1000000).ceil.toNat
  | .posInf => none
  | .negInf => some 0

/-- Wait for a time in milliseconds. -/
def waitUntil (time : Math) : Op M State := fun step σ s =>
  match nanoseconds time with
  | some t => goOnFrom L t (fun _ => unused) step σ s
  | none => Op.wait step σ s

/-! ## Suspending and waking -/

/-- Whether an agent is among these. -/
def has (k : Nat) : List Nat → Bool
  | [] => false
  | j :: js => Nat.beq j k || has k js

/-- `#suspendAgent ( _time_ )`: “suspend the surrounding agent until the time is” _time_, “performing the combined operation in
such a way that a notification that arrives after the critical section is exited but before the suspension takes effect is
not lost. The surrounding agent can only wake from suspension due to a timeout or due to another agent calling NotifyWaiter”
(§25.4.3.11). -/
def suspendAgent (time : Value M) : Op M State := fun step σ s =>
  match has (L.running s) (L.get s).woken, time with
  | true, .math _ => .value unused σ (L.set s { L.get s with woken := without (L.running s) (L.get s).woken })
  | false, .math t => waitUntil L t step σ s
  | _, _ => .stop (.stuck n%"#suspendAgent" 0 n%"argument types")

/-- `#wakeAgent ( _signifier_ )`: “Wake the agent whose signifier is” _signifier_ “from suspension.” (§25.4.3.12) The signifier
of an agent of a cluster is its number (`Cluster.begin`). -/
def wakeAgent (signifier : Value M) : Op M State := fun _ σ s =>
  match signifier with
  | .enum k => .value unused σ (L.set s { L.get s with woken := k :: (L.get s).woken })
  | _ => .stop (.stuck n%"#wakeAgent" 0 n%"argument types")

/-- `#additionalTimeout ( )`: “an implementation-defined non-negative mathematical value” (§25.4.3.14). A wait starts at a time
value, a whole number of milliseconds, so one more makes it at least as long as it was asked to be. -/
def additionalTimeout : Op M State := .pure (.math 1)

/-! ## What the operations keep -/

/-- A critical section has one agent at most. -/
def Exclusive (w : Waiting) : Prop := (w.inside.map (·.1)).Nodup

/-- What every operation keeps. -/
structure Keeps (w w' : Waiting) : Prop where
  exclusive : w.Exclusive → w'.Exclusive
  /-- The clock never goes back. -/
  clock : w.now ≤ w'.now
  /-- Where a WaiterList Record is found, the same one is found from then on. -/
  found : ∀ b j wl, find b j w.lists = some wl → find b j w'.lists = some wl

theorem Keeps.refl (w : Waiting) : Keeps w w := ⟨id, Nat.le_refl _, fun _ _ _ => id⟩

theorem Keeps.trans {w₁ w₂ w₃ : Waiting} (h₁ : Keeps w₁ w₂) (h₂ : Keeps w₂ w₃) : Keeps w₁ w₃ :=
  ⟨h₂.exclusive ∘ h₁.exclusive, Nat.le_trans h₁.clock h₂.clock, fun b j wl => h₂.found b j wl ∘ h₁.found b j wl⟩

theorem owner?_none {wl : Ref} {ps : List (Ref × Nat)} (h : owner? wl ps = none) : wl ∉ ps.map (·.1) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨r, k⟩ := p
    unfold owner? at h
    split at h
    · cases h
    · next hr =>
      have hr : r ≠ wl := fun e => by subst e; simp at hr
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun e => hr e.symm, ih h⟩

theorem leave_sublist (wl : Ref) (ps : List (Ref × Nat)) : (leave wl ps).Sublist ps := by
  induction ps with
  | nil => exact .slnil
  | cons p ps ih =>
    obtain ⟨r, k⟩ := p
    unfold leave
    split
    · exact List.sublist_cons_self _ _
    · exact ih.cons_cons _

theorem has_iff {k : Nat} {js : List Nat} : has k js = true ↔ k ∈ js := by
  induction js with
  | nil => simp [has]
  | cons j js ih =>
    simp only [has, Bool.or_eq_true, Nat.beq_eq, ih, List.mem_cons]
    exact or_congr_left eq_comm

theorem mem_without {k j : Nat} {js : List Nat} : j ∈ without k js ↔ j ∈ js ∧ j ≠ k := by
  induction js with
  | nil => simp [without]
  | cons i js ih =>
    unfold without
    split
    · next h =>
      have h := Nat.eq_of_beq_eq_true h
      subst h
      rw [ih, List.mem_cons]
      constructor
      · exact fun h => ⟨.inr h.1, h.2⟩
      · rintro ⟨rfl | h, hn⟩
        · exact absurd rfl hn
        · exact ⟨h, hn⟩
    · next h =>
      have h := Nat.ne_of_beq_eq_false h
      rw [List.mem_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h, hn⟩)
        · exact ⟨.inl rfl, h⟩
        · exact ⟨.inr h, hn⟩
      · rintro ⟨rfl | h, hn⟩
        · exact .inl rfl
        · exact .inr ⟨h, hn⟩

/-! What an operation leads to, as a change of the `Waiting` alone. -/

/-- The operation changes the state only by its `Waiting`, and that as `R` says. -/
def Does (f : Op M State) (R : State → Waiting → Waiting → Prop) : Prop :=
  ∀ step σ s s', Leads s' (f step σ s) → s' = s ∨ ∃ w, s' = L.set s w ∧ R s (L.get s) w

theorem Does.imp {L : In State} {f : Op M State} {R R' : State → Waiting → Waiting → Prop} (h : Does L f R)
    (hR : ∀ s w w', R s w w' → R' s w w') : Does L f R' := fun step σ s s' hl =>
  (h step σ s s' hl).imp id fun ⟨w, hs, hw⟩ => ⟨w, hs, hR _ _ _ hw⟩

/-- The WaiterList Records that there are stay where they are found, whatever is added. -/
theorem find_cons {b j wl : Nat} {l : Ref × Nat × Ref} {ls : List (Ref × Nat × Ref)} (h : find b j ls = some wl) (hn : find l.1 l.2.1 ls = none) :
    find b j (l :: ls) = some wl := by
  obtain ⟨b', j', wl'⟩ := l
  unfold find
  split
  · next he =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [hn] at h; cases h
  · exact h

/-- spec 013 FR6 (§25.4.2): “a lookup in the store of WaiterList Records by (_block_, _i_) will result in the same WaiterList Record in any agent in the
agent cluster.” What a lookup gives, a lookup gives again: whichever agent makes it, whatever is in the store and whatever else has changed in the
host. The WaiterList Record is still the one that is found there after every step of the cluster (`Host.Test.TestHost.cluster_step`). -/
theorem waiterList_again {block i : Value M} {step : Nat} {σ σ₁ : M.Store} {s s₁ : State} {v : Value M}
    (hL : ∀ s w, L.get (L.set s w) = w) (h : waiterList L block i step σ s = .value v σ₁ s₁) :
    ∃ b j wl, block = .record b ∧ i = .math (.int (.ofNat j)) ∧ v = .record wl ∧ find b j (L.get s₁).lists = some wl ∧
      ∀ step' σ' s', find b j (L.get s').lists = some wl → waiterList L block i step' σ' s' = .value v σ' s' := by
  unfold waiterList at h
  split at h
  · next b j =>
    have again : ∀ wl step' σ' s', find b j (L.get s').lists = some wl →
        waiterList (M := M) L (.record b) (.math (.int (.ofNat j))) step' σ' s' = .value (.record wl) σ' s' := fun wl step' σ' s' hf => by
      simp only [waiterList, hf]
    split at h
    · next wl hf => cases h; exact ⟨b, j, wl, rfl, rfl, rfl, hf, again wl⟩
    · cases h
      refine ⟨b, j, _, rfl, rfl, rfl, ?_, again _⟩
      rw [hL]; simp [find]
  · cases h

theorem waiterList_does (block i : Value M) :
    Does L (waiterList L block i) fun _ w w' => ∃ b j wl, find b j w.lists = none ∧ w' = { w with lists := (b, j, wl) :: w.lists } := by
  intro step σ s s' h
  unfold waiterList at h
  split at h
  · split at h
    · exact .inl h
    · next hf => exact .inr ⟨_, h, _, _, _, hf, rfl⟩
  · exact h.elim

theorem enterCriticalSection_does (WL : Value M) :
    Does L (enterCriticalSection L WL) fun s w w' => ∃ wl, WL = .record wl ∧ owner? wl w.inside = none ∧
      w' = { w with inside := (wl, L.running s) :: w.inside, woken := without (L.running s) w.woken } := by
  intro step σ s s' h
  unfold enterCriticalSection at h
  split at h
  · split at h
    · next hn => exact .inr ⟨_, h, _, rfl, hn, rfl⟩
    · obtain ⟨_, _, _, h⟩ := h; cases h
  · exact h.elim

theorem leaveCriticalSection_does (WL : Value M) :
    Does L (leaveCriticalSection L WL) fun _ w w' => ∃ wl, WL = .record wl ∧ w' = { w with inside := leave wl w.inside } := by
  intro step σ s s' h
  unfold leaveCriticalSection at h
  split at h
  · exact .inr ⟨_, h, _, rfl, rfl⟩
  · exact h.elim

theorem isInCriticalSection_does (WL : Option (Value M)) : Does L (isInCriticalSection L WL) fun _ _ _ => False := by
  intro step σ s s' h
  unfold isInCriticalSection at h
  split at h
  · exact .inl h
  · split at h <;> exact .inl h
  · exact h.elim

theorem goOnFrom_does (t : Nat) (value : Nat → Value M) :
    Does L (goOnFrom L t value) fun _ w w' => ∃ now, t ≤ now ∧ w.now ≤ now ∧ w' = { w with now } := by
  intro step σ s s' h
  obtain ⟨ch, v, σ', h⟩ := h
  obtain ⟨ha, h⟩ := choose_valid.mp h
  cases h
  refine .inr ⟨_, rfl, timeOf ch, ?_⟩
  cases ch with
  | now ns =>
    have h : Nat.max t (L.get s).now ≤ ns := Nat.le_of_ble_eq_true ha
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) h, Nat.le_trans (Nat.le_max_right _ _) h, rfl⟩
  | _ => cases ha

theorem waitUntil_does (time : Math) : Does L (waitUntil (M := M) L time) fun _ w w' =>
    ∃ t now, nanoseconds time = some t ∧ t ≤ now ∧ w.now ≤ now ∧ w' = { w with now } := by
  intro step σ s s' h
  unfold waitUntil at h
  split at h
  · next t ht =>
    rcases goOnFrom_does L _ _ _ _ _ _ h with h | ⟨w, h, now, hn, hw, he⟩
    · exact .inl h
    · exact .inr ⟨w, h, t, now, ht, hn, hw, he⟩
  · obtain ⟨_, _, _, h⟩ := h; cases h

/-- An agent goes on from a suspension because it was woken, or because the time has come. -/
theorem suspendAgent_does (time : Value M) :
    Does L (suspendAgent L time) fun s w w' => (L.running s ∈ w.woken ∧ w' = { w with woken := without (L.running s) w.woken }) ∨
      ∃ x t now, time = .math x ∧ nanoseconds x = some t ∧ t ≤ now ∧ w.now ≤ now ∧ w' = { w with now } := by
  intro step σ s s' h
  unfold suspendAgent at h
  split at h
  · next hk => exact .inr ⟨_, h, .inl ⟨has_iff.mp hk, rfl⟩⟩
  · rcases waitUntil_does L _ _ _ _ _ h with h | ⟨w, h, t, now, ht, hn, hw, he⟩
    · exact .inl h
    · exact .inr ⟨w, h, .inr ⟨_, t, now, rfl, ht, hn, hw, he⟩⟩
  · exact h.elim

theorem wakeAgent_does (signifier : Value M) :
    Does L (wakeAgent L signifier) fun _ w w' => ∃ k, signifier = .enum k ∧ w' = { w with woken := k :: w.woken } := by
  intro step σ s s' h
  unfold wakeAgent at h
  split at h
  · exact .inr ⟨_, h, _, rfl, rfl⟩
  · exact h.elim

/-! Every operation keeps what `Keeps` says: a critical section has one agent at most, the clock never goes back, and the WaiterList Record for an index
in a block stays the same one. -/

theorem waiterList_keeps (block i : Value M) : Does L (waiterList L block i) fun _ => Keeps :=
  (waiterList_does L block i).imp fun _ _ _ ⟨_, _, _, hn, h⟩ => h ▸ ⟨id, Nat.le_refl _, fun _ _ _ hf => find_cons hf hn⟩

theorem enterCriticalSection_keeps (WL : Value M) : Does L (enterCriticalSection L WL) fun _ => Keeps :=
  (enterCriticalSection_does L WL).imp fun _ _ _ ⟨_, _, hn, h⟩ =>
    h ▸ ⟨fun hw => List.nodup_cons.mpr ⟨owner?_none hn, hw⟩, Nat.le_refl _, fun _ _ _ => id⟩

theorem leaveCriticalSection_keeps (WL : Value M) : Does L (leaveCriticalSection L WL) fun _ => Keeps :=
  (leaveCriticalSection_does L WL).imp fun _ _ _ ⟨_, _, h⟩ =>
    h ▸ ⟨fun hw => hw.sublist ((leave_sublist _ _).map _), Nat.le_refl _, fun _ _ _ => id⟩

theorem isInCriticalSection_keeps (WL : Option (Value M)) : Does L (isInCriticalSection L WL) fun _ => Keeps :=
  (isInCriticalSection_does L WL).imp fun _ _ _ h => h.elim

theorem goOnFrom_keeps (t : Nat) (value : Nat → Value M) : Does L (goOnFrom L t value) fun _ => Keeps :=
  (goOnFrom_does L t value).imp fun _ _ _ ⟨_, _, hw, h⟩ => h ▸ ⟨id, hw, fun _ _ _ => id⟩

theorem waitUntil_keeps (time : Math) : Does L (waitUntil (M := M) L time) fun _ => Keeps :=
  (waitUntil_does L time).imp fun _ _ _ ⟨_, _, _, _, hw, h⟩ => h ▸ ⟨id, hw, fun _ _ _ => id⟩

theorem suspendAgent_keeps (time : Value M) : Does L (suspendAgent L time) fun _ => Keeps :=
  (suspendAgent_does L time).imp fun _ _ _ h => by
    rcases h with ⟨_, h⟩ | ⟨_, _, _, _, _, _, hw, h⟩
    · exact h ▸ ⟨id, Nat.le_refl _, fun _ _ _ => id⟩
    · exact h ▸ ⟨id, hw, fun _ _ _ => id⟩

theorem wakeAgent_keeps (signifier : Value M) : Does L (wakeAgent L signifier) fun _ => Keeps :=
  (wakeAgent_does L signifier).imp fun _ _ _ ⟨_, _, h⟩ => h ▸ ⟨id, Nat.le_refl _, fun _ _ _ => id⟩

/-- spec 013 FR6, §25.4.3.11: a wake-up is not lost. An agent that was woken goes on at once when it suspends itself, whatever
the time it was going to wait for. -/
theorem woken_goes_on {k : Nat} {t : Math} {step : Nat} {σ : M.Store} {s : State} (hr : L.running s = k)
    (hk : k ∈ (L.get s).woken) : ∃ w, suspendAgent L (.math t) step σ s = .value unused σ (L.set s w) := by
  unfold suspendAgent
  rw [hr, has_iff.mpr hk]
  exact ⟨_, rfl⟩

end Waiting
end Host

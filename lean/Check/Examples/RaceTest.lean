import Check.Sound
import Check.Tactic.ModelCheck

/-!
# Two deposits that race

Two processes each read a counter, then write what they read plus one. When both are done the
counter should be 2, and it is not when both read before either writes: the lost update of
spec 041 FR11's deposit race, as a hand-made system.

The processes are interchangeable, so a state and the state with the processes swapped are one
canonical form; `sorted_canonical` is the proof that lets the search use it (spec 050 FR5).
-/

namespace Check.Examples.RaceTest

/-- What a process will do next. -/
inductive Proc where
  | reads
  | writes (n : Nat)
  | done
deriving Repr, DecidableEq, Hashable, Inhabited

structure State where
  counter : Nat
  left    : Proc
  right   : Proc
deriving Repr, DecidableEq, Hashable, Inhabited

inductive Side where
  | left | right
deriving Repr, DecidableEq, Inhabited

/-- One step of a process: the counter and the process after it. `atomic` reads and writes in one
step. -/
def stepProc (atomic : Bool) (counter : Nat) : Proc → Nat × Proc
  | .reads => if atomic then (counter + 1, .done) else (counter, .writes counter)
  | .writes n => (n + 1, .done)
  | .done => (counter, .done)

def sides (l r : Proc) : List Side :=
  (if l = .done then [] else [.left]) ++ if r = .done then [] else [.right]

theorem left_mem_sides (l r : Proc) : .left ∈ sides l r ↔ l ≠ .done := by
  unfold sides
  split <;> split <;> simp_all

theorem right_mem_sides (l r : Proc) : .right ∈ sides l r ↔ r ≠ .done := by
  unfold sides
  split <;> split <;> simp_all

def race (atomic : Bool) : System where
  State := State
  Choice := Side
  choices s := sides s.left s.right
  next
    | ⟨c, l, r⟩, .left => let (c, l) := stepProc atomic c l; .state ⟨c, l, r⟩
    | ⟨c, l, r⟩, .right => let (c, r) := stepProc atomic c r; .state ⟨c, l, r⟩
  bad s := s.left == .done && s.right == .done && s.counter != 2

/-- An order on processes, to pick one of two symmetric states. -/
def Proc.rank : Proc → Nat
  | .reads => 0
  | .writes n => n + 2
  | .done => 1

theorem Proc.rank_injective : ∀ {p q : Proc}, p.rank = q.rank → p = q := by
  intro p q h
  cases p <;> cases q <;> simp [Proc.rank] at h ⊢ <;> omega

def swap (s : State) : State := ⟨s.counter, s.right, s.left⟩

/-- The canonical form: the process with the smaller rank on the left. -/
def sorted (s : State) : State := if s.left.rank ≤ s.right.rank then s else swap s

theorem sorted_swap (s : State) : sorted (swap s) = sorted s := by
  obtain ⟨c, l, r⟩ := s
  simp only [sorted, swap]
  by_cases h : l.rank ≤ r.rank
  · by_cases h' : r.rank ≤ l.rank
    · have : l = r := Proc.rank_injective (Nat.le_antisymm h h')
      subst this
      simp
    · simp [h, h']
  · have h' : r.rank ≤ l.rank := by omega
    simp [h, h']

theorem eq_or_swap_of_sorted {s t : State} (h : sorted s = sorted t) : s = t ∨ s = swap t := by
  obtain ⟨c, l, r⟩ := s
  obtain ⟨c', l', r'⟩ := t
  simp only [sorted, swap] at h ⊢
  split at h <;> split at h <;> simp_all

/-- spec 050 FR5: swapping the processes changes nothing the search looks at. -/
theorem sorted_canonical (atomic : Bool) : (race atomic).Canonical (K := State) sorted where
  step := by
    intro s t hk _ _ ch hch
    rcases eq_or_swap_of_sorted hk with rfl | rfl
    · refine ⟨ch, hch, ?_⟩
      cases (race atomic).next s ch with
      | state => exact ⟨rfl, rfl⟩
      | stuck => trivial
    · obtain ⟨c, l, r⟩ := t
      -- the same step, by the process on the other side
      cases ch with
      | left =>
        have hr : r ≠ .done := (left_mem_sides _ _).mp hch
        refine ⟨.right, (right_mem_sides _ _).mpr hr, ?_⟩
        exact ⟨sorted_swap ⟨(stepProc atomic c r).1, l, (stepProc atomic c r).2⟩,
          by simp [race, Bool.and_comm, Bool.and_left_comm]⟩
      | right =>
        have hl : l ≠ .done := (right_mem_sides _ _).mp hch
        refine ⟨.left, (left_mem_sides _ _).mpr hl, ?_⟩
        exact ⟨sorted_swap ⟨(stepProc atomic c l).1, (stepProc atomic c l).2, r⟩,
          by simp [race, Bool.and_comm, Bool.and_left_comm]⟩

def bounds : Bounds := { depth := 100, states := 1000 }

private def start : State := ⟨0, .reads, .reads⟩

/-- spec 041 FR11: the race loses an update, and the shortest run that shows it has 4 steps. -/
def race_is_found : Bool :=
  match search (sys := race false) (K := State) (fun s => s) (fun _ => 0) bounds start with
  | .violation trace s _ => trace.length == 4 && State.counter s == 1
  | _ => false
#guard race_is_found

/-- The distinct states of a search that finishes. -/
private def distinct (atomic : Bool) (key : State → State) : Option Nat :=
  match search (sys := race atomic) (K := State) key (fun _ => 0) bounds start with
  | .pass c => some c.distinct
  | _ => none

/-- spec 050 FR5: with the canonical form, the atomic version has 3 states instead of 4, and the
same verdict. -/
def canonical_form_merges_states : Bool :=
  distinct true (fun s => s) = some 4 && distinct true sorted = some 3
#guard canonical_form_merges_states

instance (a : Bool) : DecidableEq (race a).State := inferInstanceAs (DecidableEq State)
instance (a : Bool) : Hashable (race a).State := inferInstanceAs (Hashable State)

/-- spec 050 FR10: when a deposit reads and writes in one step, no update is lost; the kernel checks
the certificate of the search over canonical forms. -/
theorem atomic_is_safe : ∀ s, (race true).Reachable ⟨0, .reads, .reads⟩ s →
    (race true).bad s = false ∧ ∀ ch ∈ (race true).choices s, ∃ t, (race true).next s ch = .state t := by
  model_check (sorted_canonical true) 100

end Check.Examples.RaceTest

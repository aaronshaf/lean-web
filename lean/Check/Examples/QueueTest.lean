import Check.Sound
import Check.Tactic.ModelCheck

/-!
# A bounded queue

Push one of seven values, or take the oldest one, up to a capacity. Its states are the sequences of
at most `n` values, so a queue of capacity `n` has `1 + 7 + … + 7 ^ n` of them: 19,608 for 5,
137,257 for 6 and 960,800 for 7, the counts spec 041 FR11 records for the same example.
-/

namespace Check.Examples.QueueTest

/-- `none` takes the oldest value, `some v` pushes `v`. -/
abbrev Op := Option Nat

def queue (capacity : Nat) : System where
  State := List Nat
  Choice := Op
  choices q :=
    (if q.isEmpty then [] else [none]) ++
      if q.length < capacity then (List.range 7).map some else []
  next q op := .state (match op with
    | none => q.dropLast
    | some v => v :: q)
  bad q := capacity < q.length

/-- Distinct states and choices tried, when the search finishes. -/
def countsOf (capacity : Nat) : Option (Nat × Nat) :=
  match search (sys := queue capacity) (K := List Nat) (fun q => q) (fun _ => 0)
      { depth := 100, states := 10000000 } [] with
  | .pass c => some (c.distinct, c.transitions)
  | _ => none

/-- spec 050 FR13, spec 041 FR11: a queue of capacity 5 has 19,608 distinct states. Each nonempty
one has a value to take, each one below the capacity has seven to push. -/
def queue_counts : Bool :=
  countsOf 5 = some (19608, 19607 + 7 * (19608 - 7 ^ 5))
#guard queue_counts

instance (n : Nat) : DecidableEq (queue n).State := inferInstanceAs (DecidableEq (List Nat))
instance (n : Nat) : Hashable (queue n).State := inferInstanceAs (Hashable (List Nat))

/-- spec 050 FR10: the queue never exceeds its capacity (400 states, checked by the kernel). -/
theorem never_over_capacity : ∀ q, (queue 3).Reachable [] q → (queue 3).bad q = false ∧
    ∀ ch ∈ (queue 3).choices q, ∃ t, (queue 3).next q ch = .state t := by
  model_check (System.Canonical.id (queue 3)) 100

end Check.Examples.QueueTest

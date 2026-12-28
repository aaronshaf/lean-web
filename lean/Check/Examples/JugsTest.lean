import Check.Sound
import Check.Tactic.ModelCheck

/-!
# The water jugs

A jug of 3 liters and one of 5, a tap and a drain: is there a way to have exactly 4 liters in the
big one? The classic first example of a model checker, with known answers: 16 distinct states, and
the shortest way takes 6 moves.
-/

namespace Check.Examples.JugsTest

inductive Move where
  | fillSmall | fillBig | emptySmall | emptyBig | smallToBig | bigToSmall
deriving Repr, DecidableEq, Inhabited

/-- Liters in the small jug and in the big one. -/
structure Jugs where
  small : Nat
  big   : Nat
deriving Repr, DecidableEq, Hashable, Inhabited

def Move.all : List Move := [.fillSmall, .fillBig, .emptySmall, .emptyBig, .smallToBig, .bigToSmall]

def pour (s : Jugs) : Move → Jugs
  | .fillSmall => { s with small := 3 }
  | .fillBig => { s with big := 5 }
  | .emptySmall => { s with small := 0 }
  | .emptyBig => { s with big := 0 }
  | .smallToBig => let n := min s.small (5 - s.big); ⟨s.small - n, s.big + n⟩
  | .bigToSmall => let n := min s.big (3 - s.small); ⟨s.small + n, s.big - n⟩

/-- The system, with "the big jug holds exactly `target` liters" as the violation. -/
def jugs (target : Nat) : System where
  State := Jugs
  Choice := Move
  choices _ := Move.all
  next s m := .state (pour s m)
  bad s := s.big == target

def bounds : Bounds := { depth := 100, states := 1000 }

/-- spec 050 FR4: the shortest trace to 4 liters has 6 moves. -/
def shortest_trace_is_six_moves : Bool :=
  match search (sys := jugs 4) (K := Jugs) (fun s => s) (fun _ => 0) bounds ⟨0, 0⟩ with
  | .violation trace s _ => trace.length == 6 && Jugs.big s == 4
  | _ => false
#guard shortest_trace_is_six_moves

/-- spec 050 FR13: a search that finishes counts what it did: 16 states, 6 choices tried in each. -/
def counts_of_a_pass : Bool :=
  match search (sys := jugs 6) (K := Jugs) (fun s => s) (fun _ => 0) bounds ⟨0, 0⟩ with
  | .pass c => c.distinct == 16 && c.transitions == 16 * 6
  | _ => false
#guard counts_of_a_pass

instance : DecidableEq (jugs 6).State := inferInstanceAs (DecidableEq Jugs)
instance : Hashable (jugs 6).State := inferInstanceAs (Hashable Jugs)

/-- spec 050 FR10: the big jug never holds 6 liters, checked by the kernel from a certificate. -/
theorem never_six : ∀ s, (jugs 6).Reachable ⟨0, 0⟩ s → (jugs 6).bad s = false ∧
    ∀ ch ∈ (jugs 6).choices s, ∃ t, (jugs 6).next s ch = .state t := by
  model_check (System.Canonical.id (jugs 6)) 100

end Check.Examples.JugsTest

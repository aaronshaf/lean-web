import Check.Examples.JugsTest

/-!
# The search against brute force, and its other results
-/

namespace Check.Examples.SearchTest

open JugsTest

/-- Every state reached by exactly `n` choices, one entry per run. -/
def runsOf (sys : System) : Nat → sys.State → List sys.State
  | 0, s => [s]
  | n + 1, s => (sys.choices s).flatMap fun ch =>
    match sys.next s ch with
    | .state t => runsOf sys n t
    | .stuck _ => []

/-- The length of the shortest run that ends in a violation, by trying all runs up to `n` choices. -/
def shortestByForce (sys : System) (start : sys.State) (n : Nat) : Option Nat :=
  (List.range (n + 1)).find? fun k => (runsOf sys k start).any sys.bad

/-- The length of the trace the search reports. -/
def shortestBySearch (target : Nat) (start : Jugs) (n : Nat) : Option Nat :=
  match search (sys := jugs target) (K := Jugs) (fun s => s) (fun _ => 0)
      { depth := n, states := 1000 } start with
  | .violation trace _ _ => some trace.length
  | _ => none

/-- spec 050 FR4: on the jugs, from four starts and for every target, the search's traces are as
short as those that trying every run finds. -/
def bfs_traces_shortest : Bool :=
  [(⟨0, 0⟩ : Jugs), ⟨3, 0⟩, ⟨1, 5⟩, ⟨2, 2⟩].all fun start =>
    (List.range 7).all fun target =>
      shortestBySearch target start 5 = shortestByForce (jugs target) start 5
#guard bfs_traces_shortest

/-- spec 050 FR2: a search cut by a bound is not a pass, and says how deep it covered every run. -/
def cut_is_not_a_pass : Bool :=
  let run := fun (b : Bounds) =>
    match search (sys := jugs 6) (K := Jugs) (fun s => s) (fun _ => 0) b ⟨0, 0⟩ with
    | .cut depth _ => some depth
    | _ => none
  run { depth := 3, states := 1000 } = some 3 && run { depth := 100, states := 4 } = some 2
#guard cut_is_not_a_pass

/-- A system whose third choice cannot be carried out. -/
def breaks : System where
  State := Nat
  Choice := Unit
  choices _ := [()]
  next n _ := if n < 2 then .state (n + 1) else .stuck "out of steps"
  bad _ := false

/-- spec 050 FR2, spec 002 FR13: a run that cannot go on is reported with its choices, never counted as covered. -/
def stuck_is_not_a_pass : Bool :=
  match search (sys := breaks) (K := Nat) (fun n => n) (fun _ => 0) { depth := 10, states := 10 }
      (0 : Nat) with
  | .stuck trace why _ => trace.length == 3 && why == "out of steps"
  | _ => false
#guard stuck_is_not_a_pass

/-- spec 050 FR13: the kinds of choices tried are recorded, so a report can name the ones that never
were. The jugs' moves are numbered by their place in the list; from two full jugs with nothing
poured, one level tries all six. -/
def coverage_report : Bool :=
  let kind : Move → Nat := fun m => Move.all.idxOf m
  match search (sys := jugs 6) (K := Jugs) (fun s => s) kind bounds ⟨3, 5⟩ with
  | .pass c => c.kinds == 0b111111
  | _ => false
#guard coverage_report

end Check.Examples.SearchTest

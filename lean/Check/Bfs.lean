import Std.Data.HashSet
import Check.System

/-!
# Breadth-first search

The search of spec 050: all states within one choice of the start, then within two, and so on, so
the first violation it meets has the fewest choices (FR4). The queue holds the states as the system
gives them, with the choices that led there; the visited set holds canonical forms. A trace is
therefore a choice stream from the real start and replays as it is (FR8).

What the results mean is proved in `Check.Sound`.
-/

namespace Check

/-- A state the search found, and the choices that led to it, newest first. -/
structure Found (sys : System) where
  state : sys.State
  path  : List sys.Choice

/-- What the search did so far (spec 050 FR13). -/
structure Counts where
  /-- choices tried -/
  transitions : Nat := 0
  /-- states with different canonical forms, the start included -/
  distinct    : Nat := 1
  /-- the number of choices on the longest path tried -/
  depth       : Nat := 0
  /-- the largest number of states waiting -/
  queue       : Nat := 1
  /-- the kinds of choices tried, as bits: bit `n` is set when a choice of kind `n` was tried -/
  kinds       : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-- How far the search may go. -/
structure Bounds where
  /-- choices per run -/
  depth  : Nat
  /-- distinct states -/
  states : Nat
deriving Repr, DecidableEq, Inhabited

/-- How a search ended. Only `pass` says that the property holds (spec 050 FR2). -/
inductive Result (sys : System) where
  /-- every run within the scenario was covered, and none breaks the property -/
  | pass (counts : Counts)
  /-- a run that breaks the property: its choices and the state it ends in -/
  | violation (trace : List sys.Choice) (state : sys.State) (counts : Counts)
  /-- a run that cannot go on, and why -/
  | stuck (trace : List sys.Choice) (why : String) (counts : Counts)
  /-- a bound was reached: every run of fewer than `depth` choices was covered, and none breaks the
  property -/
  | cut (depth : Nat) (counts : Counts)

variable {sys : System} {K : Type} [BEq K] [Hashable K]

/-- The search between two states of the same level. -/
structure Level (sys : System) (K : Type) [BEq K] [Hashable K] where
  visited : Std.HashSet K
  /-- the states found for the next level, newest first -/
  next    : List (Found sys)
  counts  : Counts

/-- Try one choice of a state. -/
def tryChoice (key : sys.State → K) (kind : sys.Choice → Nat) (e : Found sys) (ch : sys.Choice) :
    Level sys K → Except (Result sys) (Level sys K)
  | ⟨visited, next, counts⟩ =>
    let counts := { counts with
      transitions := counts.transitions + 1
      kinds := counts.kinds ||| (1 <<< kind ch) }
    match sys.next e.state ch with
    | .stuck why => .error (.stuck (ch :: e.path).reverse why counts)
    | .state t =>
      if sys.bad t then .error (.violation (ch :: e.path).reverse t counts)
      else
        match visited.containsThenInsert (key t) with
        | (true, visited) => .ok ⟨visited, next, counts⟩
        | (false, visited) =>
          .ok ⟨visited, ⟨t, ch :: e.path⟩ :: next, { counts with distinct := counts.distinct + 1 }⟩

/-- Try the choices of a state, in order. -/
def expand (key : sys.State → K) (kind : sys.Choice → Nat) (e : Found sys) :
    List sys.Choice → Level sys K → Except (Result sys) (Level sys K)
  | [], l => .ok l
  | ch :: chs, l =>
    match tryChoice key kind e ch l with
    | .ok l => expand key kind e chs l
    | .error r => .error r

/-- Try every choice of every state of a level. -/
def expandAll (key : sys.State → K) (kind : sys.Choice → Nat) :
    List (Found sys) → Level sys K → Except (Result sys) (Level sys K)
  | [], l => .ok l
  | e :: es, l =>
    match expand key kind e (sys.choices e.state) l with
    | .ok l => expandAll key kind es l
    | .error r => .error r

/-- Search level by level. `fuel` levels are left; `depth` is how many are done. -/
def levels (key : sys.State → K) (kind : sys.Choice → Nat) (maxStates : Nat) :
    (fuel depth : Nat) → List (Found sys) → Std.HashSet K → Counts → Result sys
  | _, _, [], _, counts => .pass counts
  | 0, depth, _ :: _, _, counts => .cut depth counts
  | fuel + 1, depth, e :: es, visited, counts =>
    if maxStates < counts.distinct then .cut depth counts
    else
      match expandAll key kind (e :: es) ⟨visited, [], { counts with depth := depth + 1 }⟩ with
      | .error r => r
      | .ok ⟨visited, next, counts⟩ =>
        levels key kind maxStates fuel (depth + 1) next.reverse visited
          { counts with queue := max counts.queue next.length }

/-- Search from `start`. `key` is the canonical form (it has to satisfy `System.Canonical`), `kind`
numbers the kinds of choices for the coverage report. -/
def search (key : sys.State → K) (kind : sys.Choice → Nat) (bounds : Bounds) (start : sys.State) :
    Result sys :=
  if sys.bad start then .violation [] start {}
  else levels key kind bounds.states bounds.depth 0 [⟨start, []⟩]
    ((∅ : Std.HashSet K).insert (key start)) {}

end Check

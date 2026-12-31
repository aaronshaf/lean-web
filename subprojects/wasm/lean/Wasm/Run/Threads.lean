import Wasm.Run.Script

/-!
# The threads of a script

The threads of a script run in ONE of the orders that the rules allow, always the same: in each round every thread that can go on begins its next command, or takes one step of the machine. So what a script shows here holds for that order, and says nothing of the others.

A script can start threads, `(thread $T (shared (module $M)) …)`, each with commands of its own, and wait for their end, `(wait $T)`. All of them work on one store. A script without threads is one thread, whose commands run through (spec 016 FR7, FR8).

What a thread knows by name is its own: of the one that started it, it has the instances that are shared with it, and nothing that is registered.
-/

namespace Wasm.Script

open Machine hiding Store Config
open Text

/-! ## Numbers of commands -/

mutual
/-- How many commands there are in one: a thread is one, with those in it behind it. -/
def countOf (n : Node) : Nat := match n with
  | .atom _ => 0
  | .list _ nodes => match nodes with
    | .atom t :: inside => if t.text = "thread" then 1 + countAll inside else if t.text = "shared" then 0 else 1
    | _ => 1
def countAll (nodes : List Node) : Nat := match nodes with
  | [] => 0
  | n :: ns => countOf n + countAll ns
end

/-- Commands with their numbers, from `n` on. -/
def numbered : (n : Nat) → List Node → List (Nat × Node)
  | _, [] => []
  | n, c :: cs => (n, c) :: numbered (n + countOf c) cs

/-! ## Threads -/

/-- What the end of a run means for the thread that ran it. -/
abbrev Behind := Machine.Store → Said → State × Said

/-- What a thread is at. `n` is the number of its command, and `steps` how many more this can take. The store in a configuration is that of an earlier step: the one of all threads counts. -/
inductive Doing where
  /-- At its next command. -/
  | next
  | runs (n steps : Nat) (c : Machine.Config) (behind : Behind)
  /-- Asleep at a byte of a shared memory, until somebody wakes it, or up to a time. -/
  | sleeps (n steps : Nat) (c : Machine.Config) (behind : Behind) (a : MemAddr) (place : Nat) (end_ : Option Nat)
  /-- Until this thread is at its end. -/
  | joins (n thread : Nat)

structure Thread where
  state : State
  commands : List (Nat × Node)
  doing : Doing := .next

def Thread.isOver (t : Thread) : Bool := t.commands.isEmpty && match t.doing with
  | .next => true
  | _ => false

def Thread.sleepsAt (t : Thread) (a : MemAddr) (place : Nat) : Bool := match t.doing with
  | .sleeps _ _ _ _ a' place' _ => a = a' ∧ place = place'
  | _ => false

/-- When it wakes up by itself. -/
def Thread.end? (t : Thread) : Option Nat := match t.doing with
  | .sleeps _ _ _ _ _ _ end_ => end_
  | _ => none

/-- All threads of a script. -/
structure World where
  store : Machine.Store
  /-- What every thread finds. -/
  start : State
  threads : Array Thread
  /-- Those that sleep, in the order in which they began to. -/
  asleep : List Nat := []
  /-- In nanoseconds. It goes on only where every thread waits. -/
  time : Nat := 0
  /-- What came of each command, by its number. -/
  said : Array Said

namespace World

def put (w : World) (i : Nat) (t : Thread) (s : Machine.Store) : World := { w with store := s, threads := w.threads.set! i t }

/-- A command of the thread `i` is over. -/
def over (w : World) (i : Nat) (t : Thread) (n : Nat) (st : State) (said : Said) : World :=
  { w.put i { t with state := st, doing := .next } st.store with said := w.said.set! n said }

/-- The thread `i` goes on behind its wait, with this number on its stack. -/
def wake (w : World) (i answer : Nat) : World := match w.threads[i]? with
  | some t => match t.doing with
    | .sleeps n steps c behind _ _ _ =>
      { w with threads := w.threads.set! i { t with doing := .runs n steps (answered c [i32 answer]) behind }, asleep := w.asleep.filter (· ≠ i) }
    | _ => w
  | none => w

/-- The instances that a thread shares with one that it starts: `(shared (module $M))`. -/
def sharedIn (st : State) (n : Node) : Option (Option Name × Nat) := do
  let ([m], _) ← group? "shared" [n] | none
  let (inside, _) ← group? "module" [m]
  let (some name, []) := id? inside | none
  st.instances.find? (·.1 == some name)

/-- The command `(thread $T (shared (module $M))* …)`, from what is behind its first word. -/
def spawn (w : World) (i : Nat) (t : Thread) (n : Nat) (nodes : List Node) : World :=
  let st := { t.state with store := w.store }
  let (name, rest) := id? nodes
  let isShared (n : Node) : Bool := (group? "shared" [n]).isSome
  match (rest.takeWhile isShared).mapM (sharedIn st) with
  | none => w.over i t n st (.broken "no module has an instance of this name")
  | some instances =>
    let new : Thread := { state := { w.start with instances := instances.reverse }, commands := numbered (n + 1) (rest.dropWhile isShared) }
    let w := w.over i t n { st with threads := (name, w.threads.size) :: st.threads } .done
    { w with threads := w.threads.push new }

/-- The thread `i` begins its next command. -/
def next (w : World) (i : Nat) (t : Thread) : World := match t.commands with
  | [] => w
  | (n, node) :: rest =>
    let t := { t with commands := rest }
    let st := { t.state with store := w.store }
    match node with
    | .list _ (.atom ⟨"thread", _, _⟩ :: inside) => w.spawn i t n inside
    | .list _ [.atom ⟨"wait", _, _⟩, .atom ⟨_, .id name, _⟩] => match st.threads.lookup (some name) with
      | some j => w.put i { t with doing := .joins n j } w.store
      | none => w.over i t n st (.broken "there is no thread of this name")
    | node => match st.begin node with
      | .over st said => w.over i t n st said
      | .run c behind => w.put i { t with doing := .runs n mostSteps c behind } c.store

/-- So many steps of a command that runs, with the first of the choices. -/
def steps (w : World) (i : Nat) (t : Thread) (n left : Nat) (c : Machine.Config) (behind : Behind) (most : Nat) : World :=
  let ended (s : Machine.Store) (said : Said) : World := let (st, said) := behind s said; w.over i t n st said
  match Machine.run profile Machine.first (min most left) { c with store := w.store } with
  | .step c => if left ≤ most then ended c.store .tooLong else w.put i { t with doing := .runs n (left - most) c behind } c.store
  | .done s o => ended s (.ofOutcome o)
  | .wait a place width expected time c =>
    if (c.store.mems[a]?.map fun m => natAt m.bytes place (width / 8)) = some expected then
      { w.put i { t with doing := .sleeps n (left - 1) c behind a place (time.map (w.time + ·)) } c.store with asleep := w.asleep ++ [i] }
    else w.put i { t with doing := .runs n (left - 1) (answered c [i32 1]) behind } c.store
  | .notify a place most c =>
    let woken := (w.asleep.filter fun j => (w.threads[j]?.map (·.sleepsAt a place)).getD false).take most
    (woken.foldl (·.wake · 0) w).put i { t with doing := .runs n (left - 1) (answered c [i32 woken.length]) behind } c.store
  | .stuck what => ended w.store (.broken s!"the machine has no rule for {what}")
  | .host _ _ c => ended c.store (.broken "nobody answers for the host")
  | .ask _ => ended w.store (.broken "nothing to choose from")

/-- Whether a thread can go on. -/
def isReady (w : World) (t : Thread) : Bool := match t.doing with
  | .next => !t.commands.isEmpty
  | .runs _ _ _ _ => true
  | .sleeps _ _ _ _ _ _ _ => false
  | .joins _ j => (w.threads[j]?.map (·.isOver)).getD true

/-- A turn of the thread `i`: its next command, or so many steps of the one that runs. -/
def turn (w : World) (i most : Nat) : World := match w.threads[i]? with
  | none => w
  | some t => match t.doing with
    | .next => w.next i t
    | .runs n left c behind => w.steps i t n left c behind most
    | .sleeps _ _ _ _ _ _ _ => w
    | .joins n _ => w.over i t n { t.state with store := w.store } .done

/-- The thread whose wait ends first, with that time. -/
def firstEnd? (w : World) : Option (Nat × Nat) :=
  (w.asleep.filterMap fun i => (w.threads[i]?.bind (·.end?)).map (·, i)).foldl (init := none) fun first x => match first with
    | some y => some (if x.1 < y.1 then x else y)
    | none => some x

/-- A turn of every thread that can go on. Where there is none, the time goes on to the first end of a wait. -/
def round (w : World) : Option World :=
  match (List.range w.threads.size).filter fun i => (w.threads[i]?.map w.isReady).getD false with
  | [] => w.firstEnd?.map fun (time, i) => { w with time := time }.wake i 2
  | [i] => some (w.turn i mostSteps)
  | ready => some (ready.foldl (·.turn · 1) w)

/-- Until no thread can go on any more. -/
def run : (rounds : Nat) → World → World
  | 0, w => w
  | n + 1, w => match w.round with
    | some w => run n w
    | none => w

end World

/-- What comes of all commands of a script that begins in this state, by their numbers, and the state behind them. A command that no thread came to stays without an answer: somebody waits without an end before it. -/
def State.script (st : State) (commands : List Node) : State × Array Said :=
  let w := World.run (4 * mostSteps) {
    store := st.store, start := st, threads := #[{ state := st, commands := numbered 0 commands }]
    said := .replicate (countAll commands) (.broken "no thread came to this command, or to its end") }
  ((w.threads[0]?.map fun t => { t.state with store := w.store }).getD st, w.said)

end Wasm.Script

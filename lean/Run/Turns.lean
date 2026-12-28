import Host.Test.Laws

/-!
# Agents take turns

How the runner runs the agents of a test: each goes on until it has to wait for something, or until its turn is over, and
then the next one does. A turn is a run in which every step was chosen (`Cluster.turn_reaches`, spec 013 FR6), and the
choices that an operation asks for are always ones that it allows (`need_exact`).

The time is made up. It moves on with every step, and when all agents wait it jumps to the first moment that one of them
waits for. So a test that waits for ten seconds takes none, and the same files give the same run.
-/

namespace Run

open Ecma Ecma.Machine Host

variable {M : Model}

/-- The test host, as the machine sees it. -/
abbrev TestHost (M : Model) : HostOps M := (Host.Test.environment M).toOps

/-- The state of a run: the cluster, and how many nanoseconds its time has jumped. -/
structure Conf (M : Model) where
  cluster : Cluster (TestHost M)
  jumped : Nat := 0

namespace Conf

abbrev store (c : Conf M) : M.Store := c.cluster.store
abbrev host (c : Conf M) : Host.Test.State M := c.cluster.host
abbrev steps (c : Conf M) : Nat := c.cluster.steps
abbrev ledger (c : Conf M) : Ledger := c.host.ledger

end Conf

/-- The time after so many steps, in nanoseconds: every run starts at the same moment, and a step takes a microsecond. -/
def time (steps jumped : Nat) : Nat := 1700000000000000000 + 1000 * steps + jumped

/-- A random number for `Math.random`, from the number of the step (splitmix64). -/
def randomBits (steps : Nat) : UInt64 :=
  let z := (steps.toUInt64 + 1) * 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- How many steps an agent takes before the next one goes on, when there are several. -/
def turnSteps : Nat := 1000

/-- How a turn ended. -/
inductive Turn (M : Model) where
  /-- As a run of the machine ends, or with its steps used up. -/
  | ended (r : Machine.RunResult M (TestHost M))
  /-- The agent waits for a time, or, without one, for another agent. -/
  | waits (c : Config M (TestHost M)) (time : Option Nat)

/-- Run one agent until it has to wait or the run has taken `last` steps, and give it what it needs. -/
partial def turn (P : Machine.Program) (last jumped : Nat) (c : Config M (TestHost M)) (choices : List Choice) :
    IO (Turn M) := do
  match Machine.run (last - c.steps) P (TestHost M) c choices with
  | .needsChoice c =>
    let some (alg, args) := nextCall P c | return .ended (.needsChoice c)
    match Host.Test.need alg args c.store c.host with
    | .file read path =>
      let result ← try pure (.ok (← IO.FS.readBinFile path)) catch _ => pure (.error "ENOENT")
      turn P last jumped c [.io read result]
    | .random => turn P last jumped c [.random (randomBits c.steps)]
    -- a collection takes all that it can
    | .garbage objs => turn P last jumped c [.collect objs]
    | .time t =>
      let now := time c.steps jumped
      if t ≤ now then turn P last jumped c [.now now] else return .waits c (some t)
    | .others => return .waits c none
  | r => return .ended r

/-- What came of a run of all agents. -/
inductive Ended (M : Model) where
  /-- The first agent's algorithm returned. -/
  | done (v : Value M) (c : Conf M)
  | stop (why : Stop) (c : Conf M)
  | outOfSteps (c : Conf M)
  /-- Every agent waits for another one. -/
  | allWait (c : Conf M)

/-- The earlier of two times, if there is any. -/
def earlier : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- Let the agents take turns, from the agent `k` on, until the algorithm of the first one returns. The last `waiting` agents
could not go on, the first of them at the time `wake`. -/
partial def takeTurns (P : Machine.Program) (budget : Nat) (c : Conf M) (k waiting : Nat) (wake : Option Nat) :
    IO (Ended M) := do
  let A := Host.Test.agents M
  let count := 1 + (A.started c.host).length
  if waiting ≥ count then
    match wake with
    | some t => takeTurns P budget { c with jumped := c.jumped + (t - time c.steps c.jumped) } k 0 none
    | none => return .allWait c
  else
    let k := if k < count then k else 0
    let ⟨C, jumped⟩ := c
    let agents := C.agents
    if k = agents.length then
      match Cluster.step P A C k with
      | some (.next C) => takeTurns P budget ⟨C, jumped⟩ k 0 none
      | some (.stop why C) => return .stop why ⟨C, jumped⟩
      -- not while another one is in the middle of an event
      | _ => takeTurns P budget ⟨C, jumped⟩ (k + 1) (waiting + 1) wake
    else match Cluster.config A C k with
      -- it is over, or another one is in the middle of an event
      | none => takeTurns P budget ⟨C, jumped⟩ (k + 1) (waiting + 1) wake
      | some conf =>
        let first := conf.steps
        let last := if count = 1 then budget else min budget (first + turnSteps)
        match ← turn P last jumped conf [] with
        | .waits conf t =>
          let went := conf.steps > first
          let c := ⟨Cluster.put agents k conf, jumped⟩
          if went then takeTurns P budget c (k + 1) 1 t else takeTurns P budget c (k + 1) (waiting + 1) (earlier wake t)
        | .ended r => match r with
          | .outOfSteps conf _ =>
            let c := ⟨Cluster.put agents k conf, jumped⟩
            if c.steps ≥ budget then return .outOfSteps c else takeTurns P budget c (k + 1) 0 none
          | .done v conf _ =>
            let c := ⟨Cluster.put agents k conf, jumped⟩
            if k = 0 then return .done v c else takeTurns P budget c (k + 1) 0 none
          | .stop why conf _ => return .stop why ⟨Cluster.put agents k conf, jumped⟩
          | .needsChoice conf => return .stop (.unsupported n%"choice") ⟨Cluster.put agents k conf, jumped⟩

/-- The first agent calls an algorithm of the host, when the one before it has returned. -/
def call (P : Machine.Program) (alg : AlgId) (args : List (Value M)) (c : Conf M) : Except Stop (Conf M) :=
  let ⟨⟨agents, σ, s, n⟩, jumped⟩ := c
  match agents with
  | [] => .error (.stuck alg 0 n%"no agent")
  | a :: agents => match activate P alg args σ with
    | .ok (frame, σ) => .ok ⟨⟨{ a with frames := [frame] } :: agents, σ, s, n⟩, jumped⟩
    | .error why => .error why

/-- Whether the first agent only waits for a job, which is where a program is over that waits for nothing else. -/
def isIdle (P : Machine.Program) (c : Conf M) : Bool :=
  match Cluster.config (Host.Test.agents M) c.cluster 0 with
  | some conf => match nextCall P conf with
    | some (alg, _) => Nat.beq alg n%"HostTakeTask"
    | none => false
  | none => false

end Run

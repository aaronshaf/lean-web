import Ecma.Gen.Es2026.Clauses.Agents
import Ecma.Gen.Es2026.Clauses.AtomicsObject
import Ecma.Gen.Es2026.Clauses.EcmascriptSpecificationTypes
import EcmaEngine.PrimTest

/-!
# Tests of shared memory

The kernel runs the steps of §6.2.9 and §25.4.3 on a Shared Data Block, for one agent.
-/

namespace EcmaEngine.SharedTest

open Ecma Ecma.Notation Ecma.Machine EcmaEngine.Test

def bytes (ns : List Int) : Expr := .list (ns.map num)

/-- `! CreateSharedByteDataBlock(8)` -/
def newBlock : Expr := .field (.call n%"CreateSharedByteDataBlock" [num 8]) n%"Value"

/-- Exchanges 4 bytes that are 0 for others, and then again, when they are not 0 any more. Copies 6 bytes to another block. -/
def exchange (then_ : List Notation.Step) : List Notation.Step := [
  .let_ 1 n%"block" newBlock,
  .let_ 2 n%"first" (.call n%"AtomicCompareExchangeInSharedBlock"
    [var n%"block", num 2, num 4, bytes [0, 0, 0, 0], bytes [1, 2, 3, 4]]),
  .let_ 3 n%"second" (.call n%"AtomicCompareExchangeInSharedBlock"
    [var n%"block", num 2, num 4, bytes [0, 0, 0, 0], bytes [9, 9, 9, 9]]),
  .let_ 4 n%"copy" newBlock,
  .perform 5 (.call n%"CopyDataBlockBytes" [var n%"copy", num 0, var n%"block", num 1, num 6])] ++ then_

def execution : Expr := .field (.prim .agentRecord []) n%"CandidateExecution"

/-- 4 bytes in a new block. -/
def own : Expr := .field (.call n%"CreateSharedByteDataBlock" [num 4]) n%"Value"

/-- Stores bytes in a block with one event, which reads nothing. -/
def store (name order : Name) (index : Int) (payload : List Int) : Alg :=
  alg name [n%"block"] [
    .let_ 1 n%"event" (.record n%"WriteSharedMemory" [n%"Order", n%"NoTear", n%"Block", n%"ByteIndex", n%"ElementSize", n%"Payload"]
      [.lit (.enum order), .lit (.bool true), var n%"block", num index, num payload.length, bytes payload]),
    .act 2 .append [var n%"event", .field (.field (.prim .agentRecord []) n%"EventsRecord") n%"EventList"], .return_ 3 (.lit .undefined)]

/-- Loads bytes of a block with one event. -/
def load (name order : Name) (index size : Int) : Alg :=
  alg name [n%"block"] [
    .let_ 1 n%"event" (.record n%"ReadSharedMemory" [n%"Order", n%"NoTear", n%"Block", n%"ByteIndex", n%"ElementSize"]
      [.lit (.enum order), .lit (.bool true), var n%"block", num index, num size]),
    .act 2 .append [var n%"event", .field (.field (.prim .agentRecord []) n%"EventsRecord") n%"EventList"], .return_ 3 (.lit .undefined)]

def program : Machine.Program :=
  lower { algs := .ofEntries (([Ecma.Gen.Es2026.«CreateSharedByteDataBlock», Ecma.Gen.Es2026.«CopyDataBlockBytes»,
      Ecma.Gen.Es2026.«AtomicCompareExchangeInSharedBlock», Ecma.Gen.Es2026.«ByteListEqual»,
      Ecma.Gen.Es2026.«AgentSignifier»,
      alg n%"Bytes" [] (exchange [.return_ 6 (.prim .listConcat
        [var n%"first", var n%"second", .prim .bytesAt [var n%"block", num 0, num 8],
          .prim .bytesAt [var n%"copy", num 0, num 8]])]),
      alg n%"Events" [] (exchange [
        .let_ 6 n%"events" (.field (.index (.field execution n%"EventsRecords") (num 0)) n%"EventList"),
        .return_ 7 (.list [.prim .listLength [var n%"events"], .prim .listLength [.field execution n%"ChosenValues"]])]),
      -- what two agents do with a block of 8 bytes: data in the first 4, and a flag in the last 4 that says that they are there
      alg n%"NewBlock" [] [.return_ 1 newBlock],
      alg n%"Write" [n%"block"] [
        .let_ 1 n%"own" own, .return_ 2 (.call n%"CopyDataBlockBytes" [var n%"block", num 0, var n%"own", num 0, num 4])],
      alg n%"Read" [n%"block"] [
        .let_ 1 n%"own" own, .return_ 2 (.call n%"CopyDataBlockBytes" [var n%"own", num 0, var n%"block", num 0, num 4])],
      alg n%"SetFlag" [n%"block"] [.return_ 1 (.call n%"AtomicCompareExchangeInSharedBlock"
        [var n%"block", num 4, num 4, bytes [0, 0, 0, 0], bytes [1, 0, 0, 0]])],
      alg n%"SetHalf" [n%"block"] [.return_ 1 (.call n%"AtomicCompareExchangeInSharedBlock"
        [var n%"block", num 4, num 2, bytes [0, 0], bytes [1, 0]])],
      store n%"StorePlain" n%"unordered" 4 [1, 0, 0, 0], store n%"StoreWhole" n%"seq-cst" 4 [2, 0, 0, 0], store n%"StoreHalf" n%"seq-cst" 4 [3, 0],
      store n%"StoreOther" n%"unordered" 0 [1, 0, 0, 0], load n%"LoadPlain" n%"unordered" 4 4, load n%"LoadWhole" n%"seq-cst" 4 4, load n%"LoadHalf" n%"seq-cst" 4 2,
      alg n%"SeeFlag" [n%"block"] [.return_ 1 (.call n%"AtomicCompareExchangeInSharedBlock"
        [var n%"block", num 4, num 4, bytes [2, 0, 0, 0], bytes [1, 0, 0, 0]])]]).map fun (a : Alg) => (a.id, a)) } PrimTest.parser

abbrev M : Model := model .v8

def integer? : Value M → Option Int
  | .math (.int n) => some n
  | _ => none

/-- The integers of the List that an algorithm returns, and whether the agent is in the middle of an event then. -/
def result (main : Name) : Option (List Int × Bool) :=
  match start program (host .v8) main [] (0 : Nat) with
  | .error _ => none
  | .ok c => match run 3000 program (host .v8) c [] with
    | .done (.list r) c _ => ((M.elems c.store r).mapM integer?).map fun ns =>
      (ns, M.field c.store c.agent n%"IsInEvent" = .bool true)
    | _ => none

/-- spec 013 FR6 (§6.2.9.3, §25.4.3.16): a read finds the bytes that were written last. The first exchange finds 0 everywhere and
writes; the second finds what the first wrote, and writes nothing; the copy has the bytes that are there then. -/
theorem reads_find_the_last_write : result n%"Bytes" = some
    ([0, 0, 0, 0] ++ [1, 2, 3, 4] ++ [0, 0, 1, 2, 3, 4, 0, 0] ++ [0, 1, 2, 3, 4, 0, 0, 0], false) := by
  decide +kernel

/-- spec 013 FR6 (§29.2, §29.4): the events of the agent are those that the steps add: one for each byte of the two new blocks, the two
exchanges, and a read and a write for each byte of the copy. Those that read have a chosen value. -/
theorem events_are_recorded : result n%"Events" = some ([8 + 8 + 2 + 2 * 6, 2 + 6], false) := by decide +kernel

/-! ## Two agents -/

/-- What one of two agents does: an algorithm on the block, or the host lets everything that the other one did so far be before
what this one does next. -/
inductive Does where
  | run (second : Bool) (alg : Name)
  | hears (second : Bool)

/-- Runs an algorithm of an agent to its end. -/
def runAs (agent : Ref) (main : Name) (args : List (Value M)) (σ : M.Store) : Except Stop (Value M × M.Store) :=
  match start program (host .v8) main args (0 : Nat) with
  | .error why => .error why
  | .ok c => match run 3000 program (host .v8) { c with store := σ, agent } [] with
    | .done v c _ => .ok (v, c.store)
    | .stop why _ _ => .error why
    | _ => .error .invalidChoice

def eventsRecord (σ : M.Store) (agent : Ref) : Ref :=
  match M.field σ agent n%"EventsRecord" with
  | .record r => r
  | _ => 0

/-- Why two agents that do these things one after the other stop, if they do. -/
def together (what : List Does) : Option Stop :=
  match createAgent program M n%"first" none M.empty with
  | (a, σ) => match createAgent program M n%"second" (some a) σ with
  | (b, σ) => match runAs a n%"NewBlock" [] σ with
    | .error why => some why
    | .ok (block, σ) => go a b block σ what
where
  go (a b : Ref) (block : Value M) (σ : M.Store) : List Does → Option Stop
    | [] => none
    | .run second alg :: rest => match runAs (match second with | true => b | false => a) alg [block] σ with
      | .ok (_, σ) => go a b block σ rest
      | .error why => some why
    | .hears second :: rest =>
      let (one, other) := match second with | true => (b, a) | false => (a, b)
      go a b block (Memory.follow (eventsRecord σ one) (Memory.past σ (eventsRecord σ other)) σ) rest

/-- Whether they stop because of a data race. -/
def isRace (what : List Does) : Option Bool :=
  match together what with
  | none => some false
  | some (.unsupported why) => some (Nat.beq why n%"data race")
  | _ => none

/-- spec 013 FR6 (§29.6.5, §29.8, §29.9): an agent that sees the flag which another one set after writing the data can read the data,
and write it: the exchanges synchronize. So can one that the host tells. -/
theorem agents_that_synchronize :
    isRace [.run false n%"Write", .run false n%"SetFlag", .run true n%"SeeFlag", .run true n%"Read", .run true n%"Write"] =
      some false ∧
    isRace [.run false n%"Write", .hears true, .run true n%"Read"] = some false ∧
    isRace [.run false n%"SetFlag", .run true n%"SetFlag", .run false n%"SeeFlag"] = some false := by
  decide +kernel

/-- spec 013 FR6 (§29.8, §29.9): without that, reading or writing what another agent wrote is a data race; so it is when the flag was
seen before it was set, or when the two exchanges are not of the same bytes. -/
theorem agents_that_race :
    isRace [.run false n%"Write", .run true n%"Read"] = some true ∧
    isRace [.run false n%"Write", .run true n%"Write"] = some true ∧
    isRace [.run true n%"SeeFlag", .run false n%"Write", .run false n%"SetFlag", .run true n%"Read"] = some true ∧
    isRace [.run false n%"SetFlag", .run true n%"SetHalf"] = some true := by
  decide +kernel

/-- spec 013 FR6 (§29.9): what an agent writes later doesn't hide an earlier write that is in a data race: a plain one behind an atomic one, or an atomic one of four bytes behind
one of two. After a write that everything races with that raced with the earlier one, that is found with the later one: a plain write, or an atomic one of the same bytes. -/
theorem later_writes_hide_no_race :
    isRace [.run false n%"StorePlain", .run false n%"StoreWhole", .run true n%"StoreWhole"] = some true ∧
    isRace [.run false n%"StoreWhole", .run false n%"StoreHalf", .run true n%"StoreHalf"] = some true ∧
    isRace [.run false n%"StoreHalf", .run false n%"StorePlain", .run true n%"StoreHalf"] = some true ∧
    isRace [.run false n%"StoreWhole", .run false n%"StoreWhole", .run true n%"StoreWhole"] = some false ∧
    isRace [.run false n%"StorePlain", .run false n%"StoreWhole", .hears true, .run true n%"StoreWhole"] = some false := by
  decide +kernel

/-- spec 013 FR6 (§29.8): an earlier read is in no race with another agent's write, since neither reads from the other, and nor are writes of other bytes: these runs go on. -/
theorem no_race_is_made_up :
    [[.run false n%"StoreOther", .run true n%"StoreWhole"], [.run false n%"LoadPlain", .run true n%"StoreWhole"],
      [.run false n%"LoadPlain", .run false n%"LoadWhole", .run true n%"StoreWhole"], [.run false n%"LoadWhole", .run true n%"StoreHalf"],
      [.run false n%"LoadWhole", .run false n%"LoadHalf", .run true n%"StoreHalf"], [.run false n%"StoreWhole", .run true n%"StoreWhole"]].all
        (isRace · == some false) = true ∧
    [[.run false n%"StorePlain", .run true n%"StoreWhole"], [.run false n%"StoreWhole", .run true n%"StoreHalf"]].all (isRace · == some true) = true := by
  decide +kernel

/-- spec 013 FR6, spec 005 FR13 (§29.6.6): between two events of the past the order inside their agent counts. One agent stores
twice, and another one has read what the first store wrote: the first store is before what that one does next, and the second
isn't. `isBefore` says of both that they are before each other, since it is for what an agent does next, and happens-before would
not go on with it. -/
theorem order_in_one_agent :
    let first : Memory.Access := ⟨0, 0, [], true, 0, 4⟩
    let second : Memory.Access := ⟨0, 1, [], true, 0, 4⟩
    (first.happensBefore second, second.happensBefore first) = (true, false) ∧ second.isBefore first.agent first.seen = true ∧
      (first.isBefore 1 [1], second.isBefore 1 [1]) = (true, false) := by
  decide +kernel

end EcmaEngine.SharedTest

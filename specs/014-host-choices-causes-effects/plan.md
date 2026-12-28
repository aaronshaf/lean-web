# Plan: host interface, choices, causes and effects (spec 014)

Written by the check agent for milestone M1 (spec 006, "M1 assignment"). FR9 (the test host) belongs to the parser agent.

## Files

| File | Holds | Imports from `Ecma` |
|---|---|---|
| `lean/Host/Effect.lean` | `Effect` and the types it uses | no |
| `lean/Host/Choice.lean` | `Choice`, `UserEvent`, `ResponseSpec`, `Host.choose` | no |
| `lean/Host/Cause.lean` | `Origin`, `Cause`, the table of causes, `causedBy` | no |
| `lean/Host/Ledger.lean` | what every environment keeps in its state besides its queues: causes, the current cause, the effects log, reported errors | no |
| `lean/Host/Json.lean` | a small JSON value with a printer and a total reader, for the two files below | no |
| `lean/Host/Serialize.lean` | the `*.choices` format and the observation as JSON | no |
| `lean/Host/Observation.lean` | `Observation` | no |
| `lean/Host/Interface.lean` | `Op`, `Hooks` with one field per host-defined operation, `Environment`, `toOps`, `Laws`, `Host` | the seam (spec 011 FR12) |
| `lean/Host/Jobs.lean` | the promise job queue, and the two callback hooks with both causes of a job | the seam |
| `lean/Host/Machine.lean` | `Machine.host_only_through_op`, and that a step asks for a choice only where an operation does | the machine |

## Tasks, in order

1. **Data types** (FR3–FR8): the files that import nothing from `Ecma`. Shown by `Host.choose_valid`, `Host.causedBy_trans`, `Host.Causes.causedBy_iff_isCausedBy` (the bit test the checker and the kernel use says the same as the relation), `effect_has_cause`, `choices_file_roundtrip`, `observation_serializer_roundtrip`.
2. **The interface** (FR1, FR2, FR10): `Hooks` with one typed field per host-defined operation of the edition, `Laws`, `Host`, `toOps`. Shown by `hooks_cover_spec`: every algorithm the edition declares without steps is a hook, or one of nine that are listed with the reason why not.
3. **Causes of jobs, timers and listeners** (FR4, FR6): `cause_of_promise_job`, `cause_of_timer`, `cause_of_listener`, on the web environment in miniature (spec 020).
4. **`Machine.host_only_through_op`** (FR10), as soon as `Machine.step` exists.
5. **Host laws for the web environment** (FR2): `Web.hostLaws` for the hooks M1's slice uses.

## Design

- **A cause's number is its place in the run's table**, and a cause's parents have smaller numbers, so the graph has no cycles by construction. Each entry also stores the set of its ancestors as a bit mask in a `Nat`: "caused by" is one bit test, which the kernel does with one GMP operation.
- **Every task, job, timer callback, listener call and response gets its own cause**, with the causes it follows from as parents. A user event and the initial load have no parents. A response has the request's cause as its parent, so what a program does with an answer is caused by whatever made it ask.
- **Promise jobs** (FR6). ECMA-262 already has the place for the second contributor: `HostMakeJobCallback` runs when a reaction is registered and returns a record with a `[[HostDefined]]` field, and `HostCallJobCallback` receives it when the job runs. The host stores the registering cause there and joins it with the cause of the code that resolved the promise. Hosts that implement the two hooks through `Host.Ledger` get this for free.
- **Event listeners** record two contributors as well: the dispatch and the registration (`addEventListener`). A listener that a click registered and a later message triggers is caused by both.
- **Laws are about states a run reaches.** `Laws env valid` takes a predicate on the environment's state that every operation keeps (every cause a queue remembers exists, the ledger is well formed). Two laws are ours, not ECMA-262's, and every proof about effects rests on them: the ledger only grows, and a user event is a new cause without parents.
- **Choice points name what they accept.** An environment gives `Host.choose` the test for its current configuration and what to do with an accepted choice; there is no other way to build the machine's `choose` answer in an environment.
- **`*.choices` files** are JSON Lines: a header object (format version, the input's content hash, the version set), then one array per choice, `["userEvent", "click", "#go"]`. One reader and one printer serve choices and observations, and other tools read them without a special parser.
- **JSON without floating point**: numbers in these files are integers, so the reader refuses fractions and exponents instead of rounding.

## Needed from other lanes

- Machine: `Model`, `Value`, `AlgId`, `Stop`, `HostAnswer`, `HostOps`, then `Config`, `step`, `run` (spec 011 FR12).
- Notation: the ids and names of the algorithms the edition declares without steps (spec 010 FR1, FR4).

## Not in M1

- `Node.hostLaws` (M4). Module loading, `import.meta`, `eval`, finalization registry, shared memory and agent hooks have their fields and signatures, but the web environment in miniature answers them with a named `unsupported` stop, which a run reports (spec 002 FR13).
- `xtask effects --audit` (spec 052).

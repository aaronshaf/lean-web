**ID**: `011-machine-and-model` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: machine · **Builds on**: spec 001, spec 005, spec 010

# Machine and model

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The machine runs the transcribed algorithms (spec 010) one step at a time. It is generic in a **model** (what a Number, a String, an object store is) and a **host** (spec 014), and every model must satisfy stated **laws**. The concrete model of L0 is exact (spec 012); L3 is a second model refined to it (spec 032). This is the definition of what a JavaScript program does; every other layer is proved to agree with it.

## Terms

- **Model**: a structure of carriers and operations, one per sort of the spec (Number, BigInt, String, Symbol, Object, property descriptor, environment record, list, record, mathematical value), plus a store of objects and environments.
- **Laws**: propositions a model must satisfy (for example: `Number::add` is IEEE 754 addition rounded to nearest, ties to even; a store returns what was last written at an address). The abstract model is the laws; a concrete model proves them.
- **Configuration**: the machine's whole state: the algorithm frames (an algorithm id, its step, its local bindings), the execution context stack, the agent record, the job queues the host keeps, the store, the choice position, and the effects log (spec 014).
- **Step**: one transition of the machine. A run is a sequence of steps.
- **Budget**: a number of steps after which the runner stops with `outOfSteps`; it is how divergence shows in an executable run.

## The shape in Lean

```lean
namespace Ecma

/-- The sorts of the spec and their operations. -/
structure Model where
  Number : Type
  BigInt : Type
  Str    : Type
  Store  : Type
  -- … one field per sort and operation the notation's primitives need (FR2)
  laws   : Laws toOps            -- FR3

namespace Machine
structure Config (M : Model) (H : Host M) where
  frames  : List (Frame M)       -- algorithm id, step, locals
  context : List (ExecContext M) -- the execution context stack
  agent   : AgentRecord M
  store   : M.Store
  host    : H.State              -- queues, environment state (spec 014)
  effects : EffectsLog           -- spec 014 FR5
  choices : ChoicePos            -- spec 014 FR3

/-- One step. Total: it never loops, it returns the next configuration, a final result,
    a request for a choice, or a stop at an implementation limit. -/
def step (P : Program) (H : Host M) : Config M H → StepResult M H

inductive Step (P) (H) : Config M H → Choice → Config M H → Prop  -- the relation proofs use

theorem step_spec : step P H c = .needs k ∧ k.answer ch = c' ↔ Step P H c ch c'
def run (budget : Nat) (P) (H) : Config M H → ChoiceStream → RunResult M H
theorem Run.deterministic : run n P H c cs = r₁ → run n P H c cs = r₂ → r₁ = r₂
```

## Requirements

- **FR1 — A generic machine.** The machine MUST be generic in the model and the host: `Machine.step` and `Machine.Step` take `(M : Model) (H : Host M)` as parameters, and nothing in `lean/Ecma/` refers to a concrete model. It MUST also take the edition's program data as a parameter (`P : Program`), so one machine runs every edition (spec 010 FR9).
- **FR2 — Primitives.** The notation's primitives (mathematical arithmetic, comparisons, list and record operations, the store's reads and writes, conversions between mathematical values and Numbers, string concatenation and code unit access) MUST be defined as model operations, each with a one-line reference to the clause of §5.2 or §6 that defines it.
- **FR3 — Laws.** For each primitive the spec constrains, the model's laws MUST state the constraint as a proposition (`Ecma.Laws`), quoting the sentence of the spec it comes from in its doc comment. The concrete model of L0 (spec 012) MUST prove every law: `theorem EcmaEngine.laws : Ecma.Laws EcmaEngine.ops`.
- **FR4 — Lowering.** The algorithms of the transcription MUST be lowered to the machine's code by one function (`Ecma.lower`), which expands the notation's shorthands (`?`, `!`, `ReturnIfAbrupt`, implicit completion wrapping) exactly as §5.2.3 defines them, and makes every implicit choice of the spec text explicit.
- **FR5 — Total step, explicit divergence.** `Machine.step` MUST be total and structurally defined; a loop in a program shows as a run that keeps stepping. `Machine.run` takes a step budget and returns `outOfSteps` when it runs out. No `partial` definition MAY appear in `lean/Ecma/` or `lean/EcmaEngine/` (spec 005 FR6).
- **FR6 — Step function and step relation agree.** `theorem Machine.step_spec` MUST state that the executable step function and the step relation proofs use are the same transition.
- **FR7 — Determinism.** `theorem Run.deterministic` MUST hold: a configuration and a choice stream determine the run (spec 001 FR2).
- **FR8 — Implementation limits are explicit.** Where engines stop for lack of resources (call stack depth, string length, array length beyond 2^32 − 1 where the spec allows less, memory), the machine MUST stop with a named limit or raise the error the profile says engines raise (for example `RangeError` for call stack overflow in the `v8` profile, spec 012 FR8); the limits are profile parameters, not constants buried in code.
- **FR9 — Assertions.** A failed `Assert` MUST stop the run with `assertionFailed clauseId step`; such a stop is never an observation of a correct program (spec 010 FR6). Where proved, `theorem Assert.holds_<clause>` removes the check from L1 (spec 030 FR6).
- **FR10 — Tracing and stepping.** The runner MUST be able to record each step (algorithm, step number, locals that changed) and to stop at a step, an algorithm or a source position, for a debugger that shows a program running through the spec's algorithms. Tracing MUST NOT change results (spec 005 FR5).
- **FR11 — Realm setup is part of the semantics.** `InitializeHostDefinedRealm` and the creation of intrinsics MUST run through the machine from the transcription; a snapshot of a set-up realm MAY be cached by the runner only if loading it is proved to give the same configuration as running the set-up (`theorem Realm.snapshot_eq`).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO xtask deps` (no import of `EcmaEngine` from `Ecma`) | integration |
| FR2 | `TODO primitives_cite_clauses` (each primitive's doc names a clause) | unit |
| FR3 | `TODO theorem EcmaEngine.laws` | proof |
| FR4 | `TODO lower_shorthands` unit tests (one per shorthand of §5.2.3); `suite test262` | unit, conformance |
| FR5 | `TODO xtask axioms`; `TODO run_reports_out_of_steps` | proof, unit |
| FR6 | `TODO theorem Machine.step_spec` | proof |
| FR7 | `TODO theorem Run.deterministic` | proof |
| FR8 | `TODO limits_are_profile_parameters`; `suite test262` (stack overflow tests per profile) | unit, conformance |
| FR9 | `TODO machine_stops_on_failed_assert` | unit |
| FR10 | `TODO trace_does_not_change_results` (every conformance test run with and without tracing, same observations) | integration |
| FR11 | `TODO theorem Realm.snapshot_eq` | proof |

## Decision log

### DEC-1 — A step machine over a lowered program, not a big-step evaluator

A small-step machine over lowered code makes generators, async functions and jobs ordinary configurations rather than special cases, gives the debugger and step coverage (spec 010 FR8) for free, and keeps the step function total. A big-step evaluator was rejected: it needs fuel threaded through every call and makes suspension (yield, await) a second mechanism. ecma-formal uses this shape. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Laws as the interface between the machine and models

The machine is proved against laws, not against one model, so L3's faster model (spec 032) reuses every result about the machine once it proves the same laws. Accepted by vjeux, Dec 28 2026.

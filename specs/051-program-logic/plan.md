# Plan: program logic (spec 051)

Written by the check agent. The logic waits for spec 006 M7, after every subsystem (spec 001 DEC-12): what is on `main` stays as it is, and the logic lane rewrites this plan then.

## Files

| File | Holds |
|---|---|
| `lean/Logic/Shapes/Setting.lean` | what a statement is about: an environment, a program, a start and the scenario's choices; `Reachable`, `RunsAfter`, `newEffects`, `eventCause` |
| `lean/Logic/Shapes/NoEffect.lean` | the click example's shape, `Setting.NoEffectCausedBy`, the test the checker runs for it, and the proof that a finished check gives the statement |

## Tasks, in order

1. **The shapes** (FR8) over any system with a ledger (spec 014): `Invariant`, `NoEffectCausedBy`. Shown by a proof that the checker's violation test decides the second one: the proposition is the same term for the checker and for proofs (spec 041 FR4). Done.
2. **M7: a page** (FR8), its scenario, its checker run and its certificate: no click sends a request. A variant whose handler fetches has a trace, printed as a `*.choices` file and replayed on L0.

## Design

- The statement quantifies over the machine's runs from the page's source text, as spec 051 FR8 writes it: every reachable configuration, a click injected there, every later configuration, and every effect logged since: a request is not caused by that click.
- The proof is by a certificate (spec 050 FR10): the kernel runs the machine on the page. The state after the realm's setup and the page's load is one shared lemma, cut into segments; each event is one more.

## Needed from other lanes

- Machine, notation and parser: a program that runs, with the web environment's algorithms linked in (specs 010, 011, 015).

## Not there yet

Derived rules, the heap logic, tactics that execute code symbolically, specifications of built-ins (FR1–FR7, FR9–FR11).

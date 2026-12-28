# Plan: program logic (spec 051)

Written by the check agent for milestone M1 (spec 006, "M1 assignment"): FR8's shapes and the north star in miniature.

## Files

| File | Holds |
|---|---|
| `lean/Logic/Shapes/Setting.lean` | what a statement is about: an environment, a program, a start and the scenario's choices; `Reachable`, `RunsAfter`, `newEffects`, `eventCause` |
| `lean/Logic/Shapes/NoEffect.lean` | the north star's shape, `Setting.NoEffectCausedBy`, the test the checker runs for it, and the proof that a finished check gives the statement |
| `lean/Logic/Skeleton/Page.lean` | the page: a vanilla JavaScript program whose click handler updates the DOM, and its variant whose handler fetches |
| `lean/Logic/Skeleton/Theorem.lean` | `Skeleton.click_sends_nothing` |

## Tasks, in order

1. **The shapes** (FR8) over any system with a ledger (spec 014): `Invariant`, `NoEffectCausedBy`. Shown by a proof that the checker's violation test decides the second one: the proposition is the same term for the checker and for proofs (spec 041 FR4).
2. **The skeleton page** (FR8): the page's source, its scenario (one click, repeated within the scenario's bound), its checker run and its certificate. Shown by `theorem Skeleton.click_sends_nothing`.
3. **The variant** whose handler fetches: the checker's trace, printed as a `*.choices` file, replayed on L0. Shown by `skeleton_variant_trace_replays`.

## Design

- The statement quantifies over the machine's runs from the page's source text, as spec 051 FR8 writes it: every reachable configuration, a click injected there, every later configuration, and every effect logged since: a request is not caused by that click.
- The proof is by a certificate (spec 050 FR10): the kernel runs the machine on the page. The state after the realm's setup and the page's load is one shared lemma, cut into segments; each event is one more.

## Needed from other lanes

- Machine, notation and parser: a program that runs, with the web environment's algorithms linked in (specs 010, 011, 015).

## Not in M1

Derived rules, the heap logic, tactics that execute code symbolically, specifications of built-ins (FR1–FR7, FR9–FR11).

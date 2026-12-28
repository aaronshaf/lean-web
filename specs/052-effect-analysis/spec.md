**ID**: `052-effect-analysis` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: effects · **Builds on**: spec 014, spec 051

# Effect analysis

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The key lemma of the click example's proof is "no code that can run because of the click reaches a network operation". Proving it by hand for every component does not scale. The effect analysis computes, for a set of entry points, an over-approximation of the effects code can reach (through calls, closures, prototype lookups, promise reactions, timers, event listeners, and React effects through its model), and it is proved sound once. Running it on a program either produces the lemma or names a path that might reach an effect.

## Terms

- **Entry set**: the code that can run because of an event: the listeners it triggers, and everything they schedule (spec 014 FR4).
- **Abstract state**: the analysis's summary of the store: abstract objects by allocation site, the functions each property can hold, the listeners and tasks that can be registered.
- **Reachable effects**: the effect kinds (spec 014) the analysis says code in the entry set can produce.

## Requirements

- **FR1 — Soundness theorem.** `theorem Effects.sound` MUST state: if the analysis, run on program P and scenario S with event `ev`, says effect kind `k` is not reachable, then for every run of P in S, no effect of kind `k` whose cause chain includes `ev` is logged.
- **FR2 — The environment's effect sites are complete.** The analysis MUST know every environment operation that logs an effect, taken from the environments' code (spec 014 FR5), and `cargo xtask effects --audit` MUST check that every Lean function of `lean/Web/` and `lean/Node/` that appends an effect is in that list.
- **FR3 — Precision where it matters.** The analysis MUST be at least flow-insensitive, allocation-site based points-to analysis with call-site sensitivity configurable, and MUST model: closures and their captured variables, property reads through prototype chains, `bind`/`call`/`apply`, promise reactions and `await`, `setTimeout`/`queueMicrotask`/`requestAnimationFrame` callbacks, event listener registration and dispatch, dynamic property names (as unknown keys), and, from spec 006 M24 on, React's effects through the React model's interface (spec 033, spec 053).
- **FR4 — Unknown code is pessimistic.** Code the analysis cannot see (a function from outside the program, `eval`, a dynamically built function) MUST be assumed to reach every effect, unless a specification proved under spec 051 FR4–FR5 says otherwise.
- **FR5 — Explanations.** When the analysis cannot exclude an effect, it MUST print a path: the chain of calls, registrations and schedulings from the event to the effect site, with source positions, so a user or an agent can see whether it is real (then the checker should find it) or a precision loss.
- **FR6 — Tested both ways.** Soundness MUST be tested dynamically: for every run the checker explores in the worked examples and the npm corpus, effects logged with a cause in the entry set MUST be among the analysis's reachable effects. Precision MUST be measured: the share of excluded effects on a set of applications, reported per release.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO theorem Effects.sound` | proof |
| FR2 | `TODO xtask effects --audit` | integration |
| FR3 | `TODO effects_precision_cases` | unit |
| FR4 | `TODO unknown_code_reaches_everything` | unit |
| FR5 | `TODO effect_path_report` | unit |
| FR6 | `TODO effects_dynamic_soundness`, `TODO effects_precision_report` | integration |

## Decision log

### DEC-1 — One proved analysis, many lemmas

Proving the analysis sound once turns the per-program part of a proof into running the analysis, which a theorem then lifts: the click example's proof for a new component costs a run, not a manual proof, whenever the analysis is precise enough. Accepted by vjeux, Dec 28 2026.

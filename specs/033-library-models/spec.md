**ID**: `033-library-models` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: react · **Builds on**: spec 005, spec 014, spec 031, spec 050

# Library models (L4)

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Running a large library's internals step by step (React's reconciler and scheduler) is most of the cost of checking an application that uses it. L4 replaces a library's internals by a smaller model of its behavior at its public interface, for checking and proving. The user's code still runs on the real semantics. Because a property proved on the model must hold for the real library, a model must **over-approximate** it: every behavior of the real library is a behavior of the model. That fact is proved, or until then assumed as a named hypothesis; counterexamples found on a model are confirmed on the real library before they are reported.

## Terms

- **Library model**: a Lean implementation of a library's public interface (for React: components, hooks, the update queue, rendering, commits, effects, event handling) with the nondeterminism the real library hides (scheduling, batching boundaries, transition priorities) as choices.
- **Fragment**: the part of a library's interface a model covers (for example: function components with `useState`, `useReducer`, `useEffect`, `useLayoutEffect`, `useMemo`, `useCallback`, `useRef`, `useContext`, event handlers; no class components, no Suspense in phase 1). A program that uses something outside the fragment runs with the real library.
- **Over-approximation**: for every program in the fragment, every observation of a run with the real library is an observation of some run with the model.

## Requirements

- **FR1 — A model states its fragment.** A library model MUST state its fragment as a Lean predicate on programs (`Models.React.InFragment`) and as a list in its documentation; the front end and the runner MUST refuse to use the model for a program outside it and run the real library instead, saying so (spec 002 FR13).
- **FR2 — Over-approximation, proved or assumed.** Each model MUST come with `theorem Models.<Lib>.overApproximates` or, until it is proved, the named hypothesis `Models.<Lib>.Refines` (spec 005 FR4) that every theorem using the model takes. `cargo xtask assumptions` lists which theorems depend on it.
- **FR3 — Counterexamples are replayed on the real library.** A trace found with a model MUST be replayed with the real library on L0 (spec 005 FR7); if the replay does not break the property, the trace is reported as a model-only behavior (a sign the model is too loose), not as a bug in the user's code.
- **FR4 — Differential testing of models.** `cargo xtask differential react-model` MUST generate programs in the fragment (component trees, hooks, event sequences) and check that each observation of the real library on the semantics is reachable by the model (a search over the model's choices), and report observations of the model the real library never produced as looseness.
- **FR5 — Models are versioned with their library.** *(review)* A model MUST name the library releases it covers and MUST be revalidated (FR4) for every version set that uses it (spec 003 FR12); behavior that differs between releases goes into the library's release record (spec 053 FR10), not into a forked model.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO outside_fragment_uses_real_library` | unit |
| FR2 | `TODO theorem Models.React.overApproximates` or `TODO xtask assumptions` listing `Models.React.Refines` | proof |
| FR3 | `TODO model_trace_replayed_on_real_react` | integration |
| FR4 | `TODO xtask differential react-model` | differential |
| FR5 | `review` | review |

## Decision log

### DEC-1 — Over-approximation, with replay

A model that over-approximates keeps proofs sound and may produce counterexamples the real library cannot; replaying every counterexample on the real library (FR3) keeps reports precise. An exact model would be simpler to explain but much harder to keep true across library versions. Accepted by vjeux, Dec 28 2026.

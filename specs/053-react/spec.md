**ID**: `053-react` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: react · **Builds on**: spec 020, spec 033, spec 051, spec 052

# React

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

React is the first library the project carries all the way: the real React running on the semantics in a page; a model of React for speed (spec 033); the facts about React that proofs rely on (a commit runs an effect only when its dependencies changed, an event handler sees the props of the last commit, updates are batched), first stated as hypotheses, then proved against React's code; and the north-star theorem on a real component.

## Terms

- **React release**: the `react` and `react-dom` release the version set names, the latest published by default (spec 003 FR7, FR12), in its production build, plus its development build for the tests that need it.
- **React fact**: a statement about React's observable behavior that proofs use (FR4).

## Requirements

- **FR1 — Real React runs.** The React release's production build MUST load in the web environment (spec 020), create a root with `createRoot`, render a component tree, attach its event delegation at the root container, handle a click through its synthetic event system, re-render, commit, and run effects, with observations equal to Chromium's for the same page and events (spec 020 FR14).
- **FR2 — React's own tests.** A slice of React's test suite (the `react-dom` client tests and `react-reconciler` tests that run on jsdom) MUST run in the web environment instead of jsdom, with expectations (spec 004 FR5).
- **FR3 — The React model.** The model of spec 033 MUST cover phase 1's fragment: function components; `useState`, `useReducer`, `useEffect`, `useLayoutEffect`, `useMemo`, `useCallback`, `useRef`, `useContext`, `useId`; keys and reconciliation of lists; event handlers; automatic batching; StrictMode's double invocations in development builds. Class components, Suspense, transitions, `useSyncExternalStore` and server components are phase 2. The scheduler's ordering freedom is choices.
- **FR4 — React facts.** These facts MUST be stated in `lean/React/Facts.lean` as propositions about runs of programs using React (real or model), each with the React documentation sentence it formalizes:
  1. a render of a component is a call of the component function with the props and state of that render, and its result does not by itself cause effects outside React's commit;
  2. after a commit, an effect runs only if it is new or one of its dependencies changed by `Object.is`, cleanups run before the next run of the same effect, and on unmount;
  3. a state update schedules a render of the component that owns the state; updates in the same event handler are batched into one render;
  4. an event handler receives the props and state of the last committed render;
  5. React itself performs no network request and no navigation, so every such effect comes from user code, the DOM it creates (`<img src>`, `<link>`) or the libraries it calls.
  Until proved, each fact is a hypothesis (spec 005 FR4) named `React.Fact<n>`.
- **FR5 — Proving the facts.** Each fact MUST eventually be proved for the real React running on the semantics, for the fragment, or for the model together with `Models.React.overApproximates`; `cargo xtask assumptions` tracks which remain.
- **FR6 — The north star on a real component.** The repository MUST contain a small React app (a form with a save button that calls `fetch` only on submit, and a variant whose click handler indirectly fetches through an effect), its check file (spec 041), the model-checking results (the variant's trace through the effect, the original's pass), and `theorem SaveButton.click_sends_nothing` with the assumptions it takes.
- **FR7 — Release records.** Behavior that differs between React releases and matters to the model or the facts (batching rules, effect ordering, StrictMode behavior) MUST be a field of one record, `React.Release`, with a test per field per kept release; facts (FR4) are stated per release where they differ.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO react_renders_and_clicks` (observations equal to Chromium's) | differential |
| FR2 | `TODO xtask conformance react` | conformance |
| FR3 | `TODO xtask differential react-model` (spec 033 FR4) | differential |
| FR4 | `TODO theorem` statements in `lean/React/Facts.lean`; `review: each quotes React's documentation` | proof, review |
| FR5 | `TODO xtask assumptions` (count of React facts still hypotheses, per release) | proof |
| FR6 | `TODO theorem SaveButton.click_sends_nothing`; `TODO save_button_variant_trace` | proof, integration |
| FR7 | `TODO react_release_fields_tested` | unit |

## Decision log

### DEC-1 — Real React first, the model second

React runs on the semantics before any model exists, so the model can be tested against it from day one (spec 033 FR4) and every counterexample can be replayed on it (spec 033 FR3). Accepted by vjeux, Dec 28 2026.

**ID**: `053-react` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: react · **Builds on**: spec 020, spec 021, spec 033, spec 041, spec 050, spec 051

# React

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

React is the first library the project carries all the way: the real React running on the semantics, in a page and on a server; a model of React for speed (spec 033); the facts about React that proofs rely on (when a commit runs an effect, which props an event handler sees, how updates are batched), first stated as hypotheses and tested against the real release, then proved against React's code; and the click example's theorem on a real component. React has no formal standard, so its behavior is taken from the pinned release: its documentation for intent and its code and tests for truth, like Node's (spec 021 DEC-1).

## Scope

The React release the version set names, the latest published by default (spec 003 FR7, FR12), whole: every export of every entry point that its published packages list (FR12), in its production and development builds.

- **`react`:** `Component` and `PureComponent` with every lifecycle method and error boundaries (`getDerivedStateFromError`, `componentDidCatch`), `Fragment`, `Profiler`, `StrictMode`, `Suspense`, `Activity`, `ViewTransition` with `addTransitionType`, `cache` and `cacheSignal`, `createContext` (and contexts used as providers), `createElement`, `cloneElement`, `createRef`, `isValidElement`, `Children`, `forwardRef`, `lazy`, `memo`, `startTransition`, `use`, every hook (`useActionState`, `useCallback`, `useContext`, `useDebugValue`, `useDeferredValue`, `useEffect`, `useEffectEvent`, `useId`, `useImperativeHandle`, `useInsertionEffect`, `useLayoutEffect`, `useMemo`, `useOptimistic`, `useReducer`, `useRef`, `useState`, `useSyncExternalStore`, `useTransition`), `unstable_useCacheRefresh`, refs as props with cleanup functions; `act` and `captureOwnerStack`, which only the development build has; and the entry points `react/jsx-runtime` (`jsx`, `jsxs`, `Fragment`), `react/jsx-dev-runtime` (`jsxDEV`), which every compiled JSX file imports, and `react/compiler-runtime` (`c`), which code built by React Compiler imports.
- **`react-dom`:** `createPortal`, `flushSync`, `unstable_batchedUpdates`, the resource hints (`preconnect`, `prefetchDNS`, `preinit`, `preinitModule`, `preload`, `preloadModule`), form actions with `requestFormReset`, `useFormStatus` and the older `useFormState`, document metadata (`title`, `meta` and `link` hoisted to the head), style sheets with `precedence`, async scripts, custom elements with properties and events, and the `browser` export; `react-dom/client` (`createRoot` with `render`, `unmount` and its options `onCaughtError`, `onUncaughtError`, `onRecoverableError` and `identifierPrefix`; `hydrateRoot` with hydration and its mismatch handling); `react-dom/profiling`; `react-dom/server` (`renderToString`, `renderToStaticMarkup`, `renderToPipeableStream` and `resumeToPipeableStream` on Node, `renderToReadableStream` and `resume` on the web) and `react-dom/static` (`prerender`, `prerenderToNodeStream`, `resumeAndPrerender`, `resumeAndPrerenderToNodeStream`).
- **The machinery:** the `scheduler` package (with its `MessageChannel`, `setTimeout` and `setImmediate` loops, its priorities and its yielding by elapsed time), the reconciler (fibers, lanes, the render and commit phases, interruption and resumption of concurrent work), the event system (delegation at the root container, synthetic events, event priorities, discrete and continuous events), and the production and development builds with their differences (StrictMode's double invocations, warnings, `act`).
- **Every entry point:** besides those above, `react-dom/test-utils` (only `act`), `react-dom/server.browser`, `react-dom/server.bun`, `react-dom/server.edge` and `react-dom/server.node`, and `react-dom/static.browser`, `react-dom/static.edge` and `react-dom/static.node`, each with what its environment's streams are (FR2); `react`'s `react-server` condition, whose exports differ, belongs to Server Components (DEC-3), and FR12's check lists it as theirs.
- **What the release ships only in its experimental builds** is left out until a stable release has it; the channel that React's own tests run (FR3) is the stable one, and a test that only the experimental build passes is listed with that reason.
- **React Server Components** (`react-server-dom-*`) are a later phase: they need a server, a bundler's conventions and a wire format, and come when vjeux decides (DEC-3).

## Terms

- **React release**: the `react`, `react-dom` and `scheduler` release the version set names, in its production build, plus its development build for the tests and facts that need it.
- **React fact**: a statement about React's observable behavior that proofs use (FR5), with the documentation sentence it formalizes and the tests that would fail if it were false.
- **Fragment**: the part of React's API that a phase covers (FR8).

## Requirements

### Real React

- **FR1 — Real React runs in a page.** The React release's production build MUST load in the web environment (spec 020), create a root with `createRoot`, render a component tree, attach its event delegation at the root container, handle a click through its synthetic event system, re-render, commit, and run effects, with observations equal to Chromium's for the same page and events (spec 020 FR14); hydration with `hydrateRoot` of server-rendered markup MUST work the same way, with mismatches reported as the release reports them.
- **FR2 — Real React runs on a server.** `react-dom/server`'s and `react-dom/static`'s functions MUST run in the Node environment (spec 021) and the web environment's streams, giving the release's HTML byte for byte for the same tree, with streaming order and Suspense boundaries as the release produces them and the scheduling of its work as choices.
- **FR3 — React's own tests.** React's test suite (the test files of the `react`, `react-dom`, `react-reconciler`, `react-server` and `scheduler` packages, about 257 files and 4,140 tests), through the project's own runner of Jest's API (spec 004 FR22), MUST run in the web and Node environments instead of jsdom:
  - a file whose environment is a page gets a page of the web environment (spec 020);
  - a file that makes its own `JSDOM` (14 files) gets a page of the web environment made the way the file asks, through a stand-in for `JSDOM` that the runner provides;
  - a file whose environment is a server with a page (35 files) gets spec 021's Node host and a page of spec 020 together;
  - the packages the tests need that the release does not publish (`react-noop-renderer`, `internal-test-utils`, whose `package.json` says `private`) and the repository's `scripts/error-codes`, `scripts/shared`, `ReactVersions.js` and Babel configurations come from React's repository at the release's commit, pinned with it (spec 003 FR7).

  Every test has an expectation (spec 004 FR5), and none MAY be left out without its reason.
- **FR4 — The scheduler as choices.** The scheduler's ordering freedom (when a task yields, which priority runs next, when a transition is interrupted, when a passive effect is flushed) MUST come from the event loop's choices (spec 020 FR5) and its clock's (`now`, spec 020 FR6), since the scheduler yields by elapsed time (5 ms by default), and on a server from Node's event loop with `setImmediate` (spec 021); never from a fixed guess, so that a property proved holds for every schedule React may take.

### Facts

- **FR5 — React facts.** These facts MUST be stated in `lean/React/Facts.lean` as propositions about runs of programs using React (real or model), each with the sentence of React's documentation it formalizes, quoted from the documentation's repository (`reactjs/react.dev`) at a commit pinned in `external.toml` (spec 003 FR7), per release where releases differ (FR10). Each MUST have tests in the release's runs (FR6) that would fail if it were false, cases where its conditions hold and cases where they do not, run on the stable production build and, where the fact names it, the development build; no theorem MAY take a fact as a hypothesis before its tests pass.
  1. A render of a component is a call of the component function with the props, state and context of that render. React also calls component functions for other purposes, whose results and exceptions it discards: to locate a component in a component stack it calls the function again with no arguments (six calls of one component in the production build, four of them without arguments, were seen for one error). A render's result causes no effect outside React's commit, except the resources React inserts while rendering, which it may insert into the document's head before any commit, and even for a render that never commits: preloads and other resource hints, style sheets with `precedence` (whose insertion starts their load, by HTML) and async scripts.
  2. After a commit, an effect with a list of dependencies runs if it is new or one of its dependencies changed by `Object.is`, and an effect without a list runs after every commit of its component. Besides, effects are cleaned up and set up again when their subtree is hidden and shown again: all effects, layout effects first, under `Activity`; layout effects only under `Suspense`. Under StrictMode in the development build they run once more on mount (fact 9). An effect's cleanup runs before its next setup and on unmount. Layout effects run in the same task as the commit and before the next rendering opportunity's paint. In one commit, insertion effects come before layout effects component by component, not as a whole: for each component in order, its insertion cleanups, its insertion setups and its layout cleanups, and then the layout setups of all of them (an update of two components gives `i1 I1 l1 i2 I2 l2 L1 L2`), so every insertion setup comes before every layout setup, but the second component's come after the first one's layout cleanup.
  3. A state update schedules a render of the component that owns the state. Updates of the same priority made before React's render for them begins are batched into one render, unless `flushSync` separates them; an update in a transition renders apart from urgent ones, and an update made after that render began (a later microtask of the same task, a timer) renders again. An update whose value is `Object.is`-equal to the current one commits no change, though React may call the component once before it finds that out.
  4. An event handler receives the props and state of the last committed render.
  5. React's stable build itself performs no network request and no navigation, so every such effect comes from user code, from the elements and resources React inserts into the document (`<img src>`, `<link>`, the resource hints and metadata it hoists, fact 1), or from the libraries it calls.
  6. An element keeps its component's state across renders exactly when its type is the same and it is matched to the same child of its parent: by its key, wherever it moves among its siblings, or, without a key, by its index in its parent's list of children, counting every child with or without a key (`reconcileChildrenArray`; `[A(key), x]` → `[x]` makes a new `x`). The one exception is a parent whose new child is a single element and not a list: any old child with the same key and type fits it, whatever its index (`[A(key), x]` → `x` keeps `x`'s state).
  7. Refs are attached in the same pass as layout effects, children before their parents and siblings in order: a ref is attached before the layout effects of the components that contain its element, and not before those of other subtrees. On removal, layout cleanups run and then refs are detached (their cleanup called) within one component, while the element is still in the document; across components the order is parents first (`unref-root l-a unref-a`: the root's ref is detached before the child's layout cleanup and the child's ref).
  8. `flushSync` commits its updates before it returns, except when it is called while React renders or commits (in a render, an effect or a layout effect), where it cannot and the development build warns.
  9. In the development build, StrictMode calls component bodies, state initializers, reducers and memo functions twice, and on mount cleans up and sets up again layout and passive effects (not insertion effects) and detaches and attaches refs again; in the production build it changes nothing that a program observes.
  10. A transition's render may be interrupted by an urgent update and restarted, and then commits once, with its latest state. A transition started while another renders does not cancel the other's commit: both may commit, so a state between them can be committed.
  11. An error thrown while rendering a tree below an error boundary makes React render that tree once more; if it throws again, the boundary takes over and nothing of the tree that threw is committed, and if it does not, the tree's content is committed and the error goes to `onRecoverableError`. A boundary with `getDerivedStateFromError` commits its fallback; one that has only `componentDidCatch` commits an empty tree first and then, after its update, its fallback (the page shows nothing in between).
  12. An error thrown in an effect, a layout effect or a ref callback goes to the nearest error boundary above the component, as an error in rendering does, but with no second try as in fact 11: an effect that throws once gives the fallback at once. An error thrown in a cleanup goes to a boundary too, on unmount as well.
  13. A state update that a component makes to itself while it renders makes React render it again at once, before anything commits, up to React's limit of re-renders, past which it throws.
  Until proved, each fact is a hypothesis (spec 005 FR4) named `React.Fact<n>`.
- **FR6 — Testing and proving the facts.** Each fact's tests (FR5) MUST run in the cycle with the React release's builds, and each fact MUST eventually be proved for the real React running on the semantics, for the fragment, or for the model together with `Models.React.overApproximates`; `cargo xtask assumptions` tracks which remain.

### The model, the click example, releases

- **FR7 — The model.** The model of spec 033 MUST cover each phase's fragment (FR8) and be compared with the real React on generated component trees and event sequences (spec 033 FR4).
- **FR8 — Fragments by phase.** *(review)* Every phase belongs to spec 006 M24, the last milestone, which starts once the entire browser and the stack under it are complete in Lean (spec 001 FR10, DEC-10). Phase 1: function components; `useState`, `useReducer`, `useEffect`, `useLayoutEffect`, `useInsertionEffect`, `useMemo`, `useCallback`, `useRef`, `useContext`, `useId`; keys and reconciliation of lists; event handlers; automatic batching; `flushSync`; StrictMode in development builds; the JSX runtimes. Phase 2: class components with error boundaries, `Suspense` and `use`, `lazy`, transitions and `useDeferredValue`, `useSyncExternalStore`, `useOptimistic` and actions, `Activity`, `ViewTransition`, portals, resource hints and metadata, hydration, and server rendering (FR2). Phase 3: what remains of the Scope. Until a part is in, a program that reaches it MUST run on the real React (FR1) and MUST NOT use the model.
- **FR9 — The click example on a real component.** The repository MUST contain a small React app (a form with a save button that calls `fetch` only on submit, and a variant whose click handler indirectly fetches through an effect), its check file (spec 041), the model-checking results (the variant's trace through the effect, the original's pass), and `theorem SaveButton.click_sends_nothing` with the assumptions it takes.
- **FR10 — Release records.** Behavior that differs between React releases and matters to the model or the facts (batching rules, effect ordering, StrictMode behavior, which APIs exist) MUST be a field of one record, `React.Release`, with a test per field per kept release; facts (FR5) are stated per release where they differ.
- **FR11 — Theorems.** These MUST be proved, for the real React on the fragment of phase 1 once it runs (FR6's first steps):
  - `react_no_requests`: fact 5, that the stable build's own code calls no API that starts a request or a navigation (spec 020 FR8), so every request whose cause lies in React's code is a load of an element or resource it inserted;
  - `effects_follow_dependencies`: fact 2's first part, for effects with a list of dependencies, outside hiding and showing and StrictMode's extra run;
  - `batching_in_handlers`: fact 3's batching, for updates of one priority inside one event handler before React's render for them begins, with no `flushSync` between them.
- **FR12 — The Scope is every export.** A check MUST compare the Scope with the release: every entry point in the `exports` of each published package's `package.json`, and every name each entry point's modules export, in both builds; a name that the Scope does not list fails the check, and so does one that it lists and the release does not have.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO react_renders_and_clicks` (observations equal to Chromium's); `TODO react_hydrates` | differential |
| FR2 | `TODO react_server_render_matches_node` (HTML byte for byte) | differential |
| FR3 | `TODO xtask conformance react` (the packages' tests, the rest listed with reasons) | conformance |
| FR4 | `TODO scheduler_order_is_a_choice` (with the clock's choices) | unit |
| FR5 | `TODO theorem` statements in `lean/React/Facts.lean`; `TODO react_fact_tests` (each fact's cases, both builds); `review: each quotes React's pinned documentation` | proof, conformance, review |
| FR6 | `TODO xtask assumptions` (count of React facts still hypotheses, per release) | proof |
| FR7 | `TODO xtask differential react-model` (spec 033 FR4) | differential |
| FR8 | `review: each phase's fragment; programs beyond it run on the real React` | review |
| FR9 | `TODO theorem SaveButton.click_sends_nothing`; `TODO save_button_variant_trace` | proof, integration |
| FR10 | `TODO react_release_fields_tested` | unit |
| FR11 | `TODO theorem React.react_no_requests`, `TODO theorem React.effects_follow_dependencies`, `TODO theorem React.batching_in_handlers` | proof |
| FR12 | `TODO react_scope_has_every_export` | unit |

## Decision log

### DEC-1 — Real React first, the model second

React runs on the semantics before any model exists, so the model can be tested against it from day one (spec 033 FR4) and every counterexample can be replayed on it (spec 033 FR3). Accepted by vjeux, Dec 28 2026.

### DEC-2 — Exhaustive, by the release's API and by testing every fact

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." This spec names React's whole stable API, checked against the release's exports (FR12), `react-dom` with its client, server and static parts, the scheduler, the reconciler and the event system; server rendering and hydration; React's own tests through the project's runner; the scheduler's freedom as choices of the event loop and its clock; thirteen facts; fragments by phase; and three theorems for phase 1. The tooling lane's reading (Dec 28 2026), which ran React 19.3.1's builds, found that nine of the first eleven facts were false or too strong as written; they are restated by what the release does, and no fact may be used by a theorem before tests that would catch it being false pass (FR5). Coordinator's decision, Dec 28 2026.

### DEC-3 — Server Components later, by vjeux's word

React Server Components need a server, a bundler's conventions and a wire format that the release defines only through its packages; they come as a phase of their own when vjeux decides, since they widen the project beyond a page and a server. Coordinator's decision, Dec 28 2026.

### DEC-4 — React last

vjeux, Dec 28 2026, 21:47 Paris: "Can you update the overall plan to focus on completeness of subsystems before going to react work". Every phase of FR8 now belongs to spec 006 M24, after the entire browser and the stack under it, and after the example for a TypeScript app without React (spec 001 FR10, DEC-10); until then no agent works on React. Decided by vjeux, Dec 28 2026.

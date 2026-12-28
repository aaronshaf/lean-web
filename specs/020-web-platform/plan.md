# Plan: the web platform (spec 020)

Written by the check agent for milestone M1 (spec 006, "M1 assignment"): a web environment in miniature. The web-dom, web-loop and web-net lanes extend this plan from M3.

## What M1 has

`Document`, `Element`, `Text`, `appendChild`, `addEventListener`, `dispatchEvent` with capture, target and bubble, `setTimeout`, `queueMicrotask`, `fetch` as an effect with a chosen response, the next task as a choice, and causes.

## Files

| File | Holds |
|---|---|
| `spec-data/{dom,html,fetch,webidl}/<version>/` | the algorithms, in the notation (FR1), from each standard's latest published Review Draft |
| `lean/Web/State.lean` | the host state: task queues, microtask queue, timers, open requests, the clock, what the scenario still allows, the ledger (spec 014 FR10); `State.offers`, the choices allowed in a state |
| `lean/Web/Ops.lean` | the atomic host operations: the choice and effect points, and the queues |
| `lean/Web/Laws.lean` | the environment as a `Host.Host`, with `Web.hostLaws` (spec 014 FR2) |
| `lean/Web/Choices.lean` | `Web.choices_complete`: where a page waits, the machine accepts exactly what `State.offers` lists (spec 050 FR3) |
| `lean/Web/Cases.lean` | the unit tests below, computed by the kernel |

## Tasks, in order

1. **The host state and its atomic operations** (FR5, FR6, FR8): queues, timers and requests as data; which choices are allowed in a state; the effect logged when a fetch starts. Shown by unit tests on the state alone (`timer_fires_only_when_due`, `next_task_within_rules`, `response_answers_open_request`).
2. **The algorithms** (FR1), transcribed as soon as `crates/notation` can generate them: the DOM's node insertion, event listener and dispatch algorithms; HTML's event loop processing model, queue a task, queue a microtask, perform a microtask checkpoint, the timer initialization steps, and its definitions of ECMA-262's host hooks; Fetch's `fetch` method. Shown by the round trip and by cases that follow WPT's `dom/events` and `html/webappapis` tests (`dispatch_order`, `microtask_before_next_task`, `timer_order`).
3. **The bindings** for these interfaces (FR2): the M1 slice of WebIDL's binding algorithms, enough for the interfaces above.
4. **Causes** (spec 014 FR4): `cause_of_timer`, `cause_of_listener`, `cause_of_promise_job`.

## Design

- Everything with several steps is an algorithm in the notation. Lean code in `lean/Web/` holds the host state and one-step operations on it (spec 011 FR12).
- The event loop draws one choice per turn: run a task of a queue that has a runnable one, fire a timer whose time has come, answer an open request, inject a user event of the scenario, or move the clock.
- A state in which nothing is left to choose is the end of a run (the page is idle).
- The clock moves from one timer's time to the next, and may move on while a due timer has not fired: the standard lets an implementation wait longer, so both orders of two timers that are due at different times are runs. A scenario that wants timers on time says so (spec 041 FR7).
- A request whose method and URL no route of the server model names stays open: the report has to say so (spec 041 FR9).

## Needed from other lanes

- Notation: a way to add a standard (`spec-data/<standard>/<version>/`), generate it and link it (spec 010 FR11).
- Machine: records and objects with internal slots that the algorithms of the web standards can use for nodes, events, tasks.
- Tooling: `external.toml` entries for DOM, HTML, Fetch and Web IDL at their latest published Review Drafts, fetched for the round trip.

## Not in M1

The rest of the spec. An operation a page uses that is not modeled stops the run with a named `unsupported`, which the checker reports and never counts as a pass (spec 002 FR13).

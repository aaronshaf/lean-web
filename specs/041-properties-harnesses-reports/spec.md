**ID**: `041-properties-harnesses-reports` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: surface · **Builds on**: spec 014, spec 040, spec 050, spec 051

# Properties, harnesses and reports

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

What a user writes and reads. A user (often a coding agent) states what must be true in TypeScript, next to the code or in a separate `*.check.ts` file; says what world the code runs in (a page, a set of files, a server's answers) and what can happen (clicks, timers, responses); runs one command; and reads either a pass that says exactly what it covered, a trace in their own source, or a proof.

## Terms

- **State, action, invariant**: the conventions tla-ts introduced for a module: top-level `let` bindings are state, exported functions that change state are actions, exported functions that take no arguments and return `boolean` are invariants.
- **Check file**: a `*.check.ts` file that imports the code under test and declares scenarios, bounds and properties with the `lean-web` API (FR3).
- **Scenario**: a description of the world and of what can happen in it (FR6).
- **Built-in property**: a property checked without being written (FR8).

## Requirements

- **FR1 — tla-ts's conventions for plain modules.** For a module without a check file, the conventions above MUST apply: state, actions, invariants; parameter types give the values tried (FR7). A function that returns `boolean`, takes no arguments and changes state MUST be refused with an explanation rather than guessed.
- **FR2 — Exhaustive bounds from types.** The values tried for a parameter MUST come from its type in the type table (spec 040 FR5): every literal of a union of literals, `true` and `false`, and for open types (`number`, `string`, arrays, records, `Map`, `Set`, `bigint`) a default domain that includes the values where JavaScript surprises: for `number`, `-1`, `0`, `1`, `2`, `-0`, `NaN`, `Infinity`, `-Infinity`, `2 ** 53`, `0.5`; for `string`, `""`, `"a"`, a string with a lone surrogate, `"__proto__"`. A check file MAY narrow or widen a domain by name.
- **FR3 — The property API.** The package `lean-web` (types only at runtime outside a check) MUST provide, at least:
  - `invariant(name, () => boolean)`;
  - `never(effect)` and `always(predicate)` over effects and states, with one effect pattern for every effect kind that spec 014 FR5 defines, generated from its list (spec 014 Annex E) so that no kind lacks one, each with that kind's fields as optional filters: `request({ kind?, method?, url?, destination?, initiatorType? })` with Fetch's destination and initiator type, `connection({ origin? })`, `navigation({ url? })`, `windowChange({ action? })`, `send()`, `storageWrite({ area?, key? })`, `console({ level? })` (with `consoleError()` for its errors), `write({ stream? })`, `fsChange({ path? })`, `childProcess({ command? })`, `signal()`, `statement()`, `processExit({ code? })`, `prompt({ kind? })` (a permission request is one), `printing()`, `clipboardWrite()`, `download()`, `notificationShown()`, `device({ api? })`, `draw()`, `play()`, `forcedLayout()`, `layoutShift()`, `blocked({ policy? })` and `other(name)`; `network()` for every one that reaches the network (`Effect.isRequest`); and `longTask()`, which is no effect but a task over its time (spec 022 FR17). An API whose effect is not logged yet stops the run with its name (spec 014 FR20), so no pattern passes because its effect is missing;
  - `causedBy(event)` to restrict an effect pattern to effects whose cause chain includes the event (spec 014 FR6): `never(request().causedBy(click("#save")))`;
  - temporal forms `eventually`, `leadsTo`, with fairness assumptions named in the check;
  - `equivalent(f, g)` for two functions (spec 051 FR10);
  - `linearizable(service)` for concurrent calls of async functions, as tla-ts checks for services.
- **FR4 — Properties are compiled to Lean statements.** Every property MUST be translated to a Lean proposition about L0 runs of the program's input (spec 001 FR11) by one translation in `lean/Logic/Properties/`, the same proposition for the checker (spec 050) and for proofs (spec 051).
- **FR5 — Rules about what was meant are the user's.** *(review)* Reports MUST say that a pass means the stated properties held, and nothing more; documentation MUST show how to check that a property can fail (a variant expected to fail), as tla-ts's guides do.
- **FR6 — Scenarios.** A check file MUST be able to declare, for the web target: the page (an HTML document, or a component to mount), the server model (responses per URL pattern, with alternatives the checker tries, and delays), the user events allowed, one form for every kind of `userEvent` that spec 014 Annex D lists, from spec 020 FR7 and FR22 and the specs of the other APIs, generated from that list (`click(selector)`, `dblclick(selector)`, `auxclick(selector)`, `contextmenu(selector)`, `activate(selector)` without a pointer or a key, `type(selector, values)` with composition for input methods, `press(key)`, `hover(selector)`, `scroll(selector, amounts)`, `wheel(selector, amounts)`, `drag(from, to)`, `touch(points)`, `focus(selector)`, `paste(selector, values)` with `copy` and `cut`, `resize(sizes)`, `back()` and `forward()`, `online()` and `offline()`, `zoom(levels)`, `preference(feature, values)` and `orientation(values)`, `edit(inputTypes)` for undo, redo and formats, `autofill(values)`, `select(ranges)`, `blur()`, `visibility(states)`, `moveWindow()`, `find(texts)`, `closeRequest()`, `reload()`, `navigate(urls)`, `print()`, `media(actions)`, `notification(actions)`, `permission(name, states)`, `install()` and `leave()`), each with counts, timer and clock bounds, and layout values (spec 020 FR12); for the node target: argv, env, the virtual file system, stdin, signals, and the server, client, DNS, process, terminal and database models (spec 021). Everything in a scenario becomes choices (spec 014 FR3).
- **FR7 — Bounds are explicit and reported.** Every bound (domain sizes, number of events, depth, number of concurrent calls, steps per task) MUST have a default printed at the start of a run and MUST be changeable by name in the check file or on the command line.
- **FR8 — Built-in properties.** Without any written property, a run MUST check: no uncaught exception and no unhandled rejection (configurable per error type, `TypeError`, `RangeError`, `ReferenceError` on by default); every value returned by an exported function and every value read through a cast is within its declared type (with `strictNullChecks`); no run of a task exceeds its step bound (reported as a possible infinite loop, with its trace).
- **FR9 — Nothing silently skipped.** An action whose parameters have no domain, a scenario element outside the semantics' scope, or a search cut by a bound MUST be reported, and the run MUST exit non-zero unless the check file allows that item by name (`allowSkip("record")`) (spec 002 FR13).
- **FR10 — Reports.** A failure MUST print: the property, the trace as steps in TypeScript source terms (the action or event, its arguments, the source location, the state change as a diff, the effects with their causes), and the choice stream file that replays it (spec 014 FR7). A pass MUST print what was covered (FR7, FR9) and, when a proof was produced, the theorem name and the assumptions it takes (spec 005 FR4). `--json` MUST give the same content in a documented schema for agents. Exit codes: 0 pass, 1 usage, 10 property violated, 11 built-in property violated, 12 skipped without allowance, 13 search cut by a bound without allowance, 20 proof failed, 30 internal error.
- **FR11 — The worked examples.** The repository MUST keep these examples with their expected results as tests: tla-ts's counter, the deposit race (both versions), the round-to-even case, the deposit with `NaN`, the queue at lengths 5, 6 and 7 (the counts tla-ts and the December 2026 prototype printed: 4, 11 and 11 distinct states; 19,608, 137,257 and 960,800 distinct states for the queues), and the north-star property on a vanilla page, on a TypeScript app (spec 006 M5, M7), and, from spec 006 M24 on, on a React component (spec 053 FR9).
- **FR12 — Project configuration.** A project MAY have a `lean-web.toml` naming its target (`web` or `node`), its bundler plugin (spec 040 FR11), its version set or single version overrides (spec 003 FR12; for example the Node release it deploys on), and default bounds. Every run MUST print the versions it used.

## The north star, as a user writes it

```ts
// save-button.check.ts
import { scenario, never, request, click } from "lean-web";
import { App } from "./App";

export default scenario({
  page: { mount: App },
  server: { "GET /api/items": [{ status: 200, json: [] }, { status: 500 }] },
  events: [click("#save", { times: 2 })],
  check: never(request().causedBy(click("#save"))),
});
```

`lean-web check save-button.check.ts` model checks it; `lean-web prove save-button.check.ts` produces the theorem (spec 051 FR8).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO plain_module_conventions` | unit |
| FR2 | `TODO default_domains_include_edges` | unit |
| FR3 | `TODO property_api_types` (type-checks with the pinned TypeScript) | unit |
| FR4 | `theorem Logic.noEffectCausedBy_of_pass` (what the checker tests proves the proposition); `TODO theorem Properties.translate_sound` (the checker's and the prover's proposition are the same term) | proof |
| FR5 | `review: report wording and docs` | review |
| FR6 | `TODO scenario_to_choices` | unit |
| FR7 | `TODO bounds_printed_and_overridable` | unit |
| FR8 | `TODO builtin_properties_cases` | unit |
| FR9 | `TODO skip_without_allowance_fails` | unit |
| FR10 | `TODO report_golden_files`, `TODO report_json_schema` | unit |
| FR11 | `TODO worked_examples` | integration |
| FR12 | `TODO project_config_cases`; `TODO run_prints_versions` | unit |

## Decision log

### DEC-1 — tla-ts's conventions, plus typed check files

Plain modules keep tla-ts's conventions, which work without writing anything new. Check files use a typed API instead of JSDoc tags, so properties are checked by TypeScript, autocompleted, and refactored with the code. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Default domains include JavaScript's surprises

Defaulting `number` to small integers hides the bugs JavaScript is known for (`NaN` passing `amount <= 0`, precision past `2 ** 53`). The default domains include those values (FR2). Accepted by vjeux, Dec 28 2026.

### DEC-3 — Exhaustive

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." The property API now has a pattern for every effect kind of spec 014, generated from its list, and scenarios a form for every kind of user event of spec 020, so that no effect or input of the semantics is out of reach of a check file. The tooling lane's reading found inputs that no web spec had (going online or offline, zoom, a change of color scheme or orientation, the user's scrolling): spec 020 FR7 now has them as user events, and FR6 a form for each. Coordinator's decision, Dec 28 2026.

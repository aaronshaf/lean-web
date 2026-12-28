**ID**: `020-web-platform` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: web-dom, web-loop, web-net · **Builds on**: spec 010, spec 011, spec 014

# Web platform

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The browser as a host (spec 014): the DOM, events, the HTML event loop, timers, messaging, Fetch and every other way a page reaches the network, URL, Encoding, storage, and user input as choices. Its first target is what React DOM and typical application code use, so that a React app can load, render and handle a click on the semantics with the observations a real browser gives.

This spec is the core of the whole browser (DEC-6). The rest has its own specs: CSS, style, layout and rendering (spec 022); graphics and media (spec 023); workers, storage, networking and device APIs (spec 024). Until each is built, what depends on it is a choice or an over-approximated effect, so a proof is sound at every phase and each phase only makes answers more precise.

Like ECMA-262, the WHATWG standards are written as algorithms in prose, so they are transcribed in the same notation (spec 010) and checked against their text, and their WebIDL fragments generate the JavaScript bindings.

## Terms

- **Standards**: DOM, HTML, Fetch, Streams, URL, Encoding, WebIDL, Console, Storage (WHATWG), UI Events and Pointer Events (W3C). The version set picks a version of each: for a WHATWG standard, its latest published Review Draft by default; for a W3C standard, its latest published version (spec 003 FR7, FR12).
- **Bindings**: the JavaScript objects, constructors, attributes and operations WebIDL defines for each interface, with its conversion and overload resolution rules.
- **Page**: one document in one browsing context, with its window, its event loop and its network; the unit a harness loads (spec 041).
- **Rendering opportunity**: the point of the event loop where the HTML standard runs animation frame callbacks and observers; when one happens is a choice.
- **Server model**: the responses a harness or a test provides for requests, as data; responses are given to the run as choices (spec 014 FR3).

## Requirements

- **FR1 — Standards as data.** The algorithms of the standards in scope MUST be transcribed into the notation (spec 010 FR1) in `spec-data/<standard>/<version>/` (dom, html, fetch, streams, url, encoding, webidl, console, storage, uievents), each version beside the others (spec 003 FR13), checked by a round trip against that version's published source (Bikeshed or Wattsi output), and run by the machine like ECMA-262's. Hand-written Lean is limited to the primitives the notation needs and to the choice and effect points of spec 014. An algorithm a standard gives as steps MUST be transcribed step by step and compared step by step by the round trip. A definition a standard gives only as a sentence (a node's root, a document being fully active) MUST be a reading (spec 022's term): steps written beside the quoted sentence, which `gen --check` counts and lists, and which a second agent has read before they land, named in the commit. No transcription MAY answer with a constant or skip a step where the standard computes something: such a place MUST stop with `unsupported` and its section until it is transcribed. A step that differs from its text MUST have its page in `docs/spec-issues/` and its entry in `DIFFERENCES.md`, or it is a bug.
- **FR2 — Bindings from WebIDL.** The JavaScript interface objects, prototypes, attributes, operations, constructors, iterable/maplike/setlike declarations, `[LegacyUnforgeable]`, `[Exposed]`, `[Replaceable]`, event handler attributes and legacy platform object behaviors (named and indexed properties) MUST be generated from the standards' WebIDL by the WebIDL standard's ECMAScript binding algorithms, which are themselves transcribed. `test-webidl`-style checks: `WPT webidl/ecmascript-binding/` and the `idlharness.js` tests of each directory in scope.
- **FR3 — DOM, phase 1.** The DOM standard's nodes and trees MUST be complete: `Node`, `Document`, `DocumentType`, `DocumentFragment`, `Element`, `Attr`, `CharacterData`, `Text`, `Comment`, `ProcessingInstruction`, mutation algorithms (insert, append, replace, remove, adopt, clone), live collections (`HTMLCollection`, `NodeList`, `NamedNodeMap`, `DOMTokenList`), `MutationObserver` (with its microtask), `AbortController`/`AbortSignal`, `EventTarget`, `Event`, `CustomEvent`, event dispatch with capture, target and bubble phases, `once`, `passive`, `signal`, `stopPropagation`, `stopImmediatePropagation`, `preventDefault`, `composedPath`, and activation behavior. Shadow trees and slots are phase 2. `querySelector`/`matches`/`closest` need Selectors: a selector engine for Selectors Level 4's structural, attribute, combinator and pseudo-class subset used by React and testing libraries is phase 1; the rest is phase 2.
- **FR4 — HTML elements, phase 1.** The HTML element interfaces React DOM creates and sets properties on (`HTMLElement` and its global attributes, `HTMLDivElement`, `HTMLSpanElement`, `HTMLButtonElement`, `HTMLInputElement` with its value, checkedness and selection, `HTMLTextAreaElement`, `HTMLSelectElement`, `HTMLOptionElement`, `HTMLFormElement`, `HTMLAnchorElement`, `HTMLImageElement`, `HTMLScriptElement`, `HTMLLinkElement`, `HTMLIFrameElement`, `HTMLLabelElement`, the heading, list, table and text-level elements) MUST be present with attribute reflection, focus, and the activation behavior of buttons, links, labels, inputs and forms. The HTML parser MUST be in phase 1 (DEC-3): the tokenizer, tree construction (insertion modes, the adoption agency algorithm, foster parenting), the fragment parsing algorithm behind `innerHTML`, `outerHTML`, `insertAdjacentHTML`, `DOMParser` and `Range.createContextualFragment`, and the parsing of a page's initial document, with `<script>` elements processed as the standard says (classic and module scripts, `async`, `defer`).
- **FR5 — The event loop.** The HTML event loop's processing model MUST be modeled: task sources and task queues, the choice of the next task among runnable queues (spec 014 FR3: `nextTask`, within the standard's rules), microtask checkpoints after each task and callback, `queueMicrotask`, promise jobs through `HostEnqueuePromiseJob`, rendering opportunities as choices with `requestAnimationFrame` callbacks in order, `requestIdleCallback` (phase 2), `MessageChannel`/`MessagePort`/`postMessage` and `window.postMessage`, `BroadcastChannel` (phase 2), and `structuredClone` with the structured serialization algorithm.
- **FR6 — Timers.** `setTimeout`, `setInterval`, `clearTimeout`, `clearInterval` MUST follow the HTML timer initialization steps, including nesting levels and the 4 ms clamp, with the clock advanced by choices (`now`) and a timer allowed to fire (`timerFires`) only when its time has come on that clock; order between timers with the same deadline follows the standard.
- **FR7 — User input as choices.** User interaction MUST enter only as `userEvent` choices from the harness's set (spec 041 FR6): a click MUST be dispatched as the UI Events and Pointer Events standards order it (`pointerdown`, `mousedown`, focus change, `pointerup`, `mouseup`, `click`, with activation behavior), text input as `beforeinput`/`input`/`change` with the value change, key presses as `keydown`/`keypress`/`keyup` with default actions, and focus and blur through the focus update steps.
- **FR8 — Every way to the network is an effect.** Every algorithm that starts a fetch MUST log an effect (spec 014 FR5) with the request's destination, method and URL at the point the Fetch standard's fetch algorithm starts: `fetch()`, `XMLHttpRequest.send` (phase 2), `WebSocket` and `EventSource` construction, `navigator.sendBeacon`, image, script, stylesheet, iframe, media, `<link rel>` preload/prefetch/preconnect/modulepreload, `srcset` and `picture` selection, form submission, navigation (`location` assignments, `history` traversal leaving the document, link activation, `window.open`), and CSS `url()` loads: until CSS is modeled (spec 022), setting a `style` attribute, a `<style>` element's text or a stylesheet that contains `url(` MUST log a `request` effect with kind `cssMaybe`, an over-approximation that keeps "no request" proofs sound. A navigation also counts as a request in properties (`Effect.isRequest`), since it loads a document.
- **FR9 — Fetch and responses.** `fetch()`, `Request`, `Response`, `Headers` and body mixins (`text`, `json`, `arrayBuffer`, `blob`, `formData`) MUST follow the Fetch standard, with network responses (status, headers, body, or a network error, and when they arrive) given by `response` choices drawn from the harness's server model. Origins, CORS, credentials and cookies are phase 2 (DEC-4); until then every response is treated as same-origin and the harness's server model must say so, and every request is an effect whatever its origin. Bodies MUST be streams as the Fetch standard defines them, so the Streams standard (`ReadableStream`, `WritableStream`, `TransformStream`, readers, piping, queuing strategies) is in phase 1 (DEC-5).
- **FR10 — URL, Encoding, storage, console, navigator.** The URL standard's parser and `URL`/`URLSearchParams`; the Encoding standard's `TextEncoder`/`TextDecoder` for UTF-8, UTF-16LE/BE and the legacy single-byte encodings; `localStorage` and `sessionStorage` (writes logged as effects); `console` methods (effects); `navigator` with the profile's user agent; `crypto.getRandomValues` and `crypto.randomUUID` (random choices) MUST be in phase 1. IndexedDB, Web Crypto's `subtle`, workers and service workers are in spec 024.
- **FR11 — WPT in scope.** These WPT directories MUST run under spec 004 FR2, phase 1 first: `dom/nodes`, `dom/events`, `dom/collections`, `dom/abort`, `html/webappapis/timers`, `html/webappapis/microtask-queuing`, `html/webappapis/scripting/event-loops`, `html/webappapis/structured-clone`, `webmessaging`, `html/dom` (reflection), `url`, `encoding`, `fetch/api/{basic,headers,request,response,abort,body}`, `webstorage`, `uievents/order-of-events`, `webidl/ecmascript-binding`, `console`, `html/syntax/parsing` (the html5lib tests), `domparsing`, `streams`. Phase 2 adds `dom/ranges`, `dom/traversal`, `shadow-dom`, `xhr`, `websockets`, `eventsource`, `html/semantics/forms`, `html/browsers/history`, `fetch/api/cors`, `cookies`.
- **FR12 — Layout is a choice until spec 022.** APIs whose results depend on layout or style (`getBoundingClientRect`, `offset*`, `client*`, `scroll*`, `getComputedStyle`, `IntersectionObserver`, `ResizeObserver`, `matchMedia`) MUST return values given by choices from a domain the harness sets (default: zeros and one non-zero size), and MUST NOT be compared in differential tests, until spec 022's phase that defines them is on `main`; from then on they MUST come from spec 022.
- **FR13 — The DOM serializer.** The final DOM of a run (spec 001 FR3) MUST be serialized by the HTML fragment serialization algorithm, with form control state (values, checkedness, selection) and focus appended, so observations compare with Chromium's and Firefox's.
- **FR14 — Differential against browsers.** `cargo xtask differential chromium`, `firefox` and, from phase 2, `webkit` MUST run generated DOM programs (spec 004 FR6) and compare: the DOM serialization after each task, the order of event listener invocations with their event types and phases, the effects log, and console output.
- **FR15 — Forced layout is an effect, phase 1.** The environment MUST keep whether style and layout are out of date: any DOM mutation, attribute change, `style` change or style sheet change since the last rendering opportunity makes them so, and a rendering opportunity makes them current. When an API of FR12 runs while they are out of date, it MUST log a `forcedLayout` effect (spec 014 FR5) with its cause and the API's name, before returning its chosen value. This over-approximates what the standards would invalidate, so "an event forces no synchronous layout" proved now stays true when spec 022 FR3 makes invalidation exact.
- **FR16 — The whole browser, assigned.** Every interface and algorithm a browser exposes to pages MUST belong to this spec or to spec 016, 017, 022, 023, 024, 026, 027 or 029, over the sub-projects of spec 060, as spec 024 FR9's inventory lists. Until it is modeled, a run that reaches it MUST stop as `unsupported` with its name (spec 004 FR17, spec 002 FR13).
- **FR17 — Editing and selection, phase 2.** The Selection API, Input Events, `contenteditable` and the editing commands MUST follow their drafts, with each browser profile's behavior where the drafts are silent or the browsers differ (spec 001 FR13).
- **FR18 — MIME sniffing, phase 2.** Every place where HTML and Fetch sniff a resource's type MUST follow the WHATWG MIME Sniffing standard.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO xtask gen --check` (round trip of each standard; readings counted and listed); `TODO no_constant_answers` (no transcribed algorithm returns a constant where its standard computes); `review: each reading read by a second agent` | integration, unit, review |
| FR2 | `suite wpt/webidl/ecmascript-binding`; idlharness tests of each directory | conformance |
| FR3 | `suite wpt/dom/nodes`, `suite wpt/dom/events`, `suite wpt/dom/collections`, `suite wpt/dom/abort` | conformance |
| FR4 | `suite wpt/html/dom`; `TODO restricted_html_subset_cases` | conformance, unit |
| FR5 | `next_task_within_rules`, `queue_gives_its_first_task`; `suite wpt/html/webappapis/microtask-queuing`, `suite wpt/html/webappapis/scripting/event-loops`, `suite wpt/webmessaging`, `suite wpt/html/webappapis/structured-clone` | unit, conformance |
| FR6 | `timer_fires_only_when_due`, `equal_timers_fire_in_order`, `shorter_timer_does_not_wait`, `due_timer_may_be_late`; `suite wpt/html/webappapis/timers` | unit, conformance |
| FR7 | `events_run_out`; `suite wpt/uievents/order-of-events`; `TODO click_sequence_matches_chromium` | unit, conformance, differential |
| FR8 | `request_logs_effect`; `TODO every_fetch_site_logs_effect` (one test per item of the list); `TODO xtask effects --audit` | unit, integration |
| FR9 | `response_answers_open_request`, `no_route_no_response`; `suite wpt/fetch/api/*` | unit, conformance |
| FR10 | `suite wpt/url`, `suite wpt/encoding`, `suite wpt/webstorage`, `suite wpt/console` | conformance |
| FR11 | `TODO xtask conformance wpt` | conformance |
| FR12 | `TODO layout_values_are_choices` | unit |
| FR13 | `TODO serializer_matches_chromium` | differential |
| FR14 | `TODO xtask differential chromium`, `TODO xtask differential firefox` | differential |
| FR15 | `TODO layout_read_after_write_logs_forced_layout`; `TODO read_after_frame_logs_nothing` | unit |
| FR16 | `TODO xtask web-apis --inventory` (spec 024 FR9) | integration |
| FR17 | `TODO suite wpt/selection`, `TODO suite wpt/input-events`, `TODO suite wpt/editing` | conformance |
| FR18 | `TODO suite wpt/mimesniff` | conformance |

## Decision log

### DEC-1 — Transcribe the WHATWG standards like ECMA-262

The WHATWG standards are algorithmic prose too, so the same notation and round trip apply, and the bindings come from their WebIDL. Hand-writing a DOM in Lean was rejected for the same reasons as a hand-written JavaScript interpreter (spec 001 DEC-5). Accepted by vjeux, Dec 28 2026.

### DEC-2 — No layout, no painting (superseded by DEC-6)

Layout and rendering are huge and rarely what application properties are about. Values that depend on them are choices (FR12), and CSS-triggered loads are over-approximated (FR8), which keeps "no request" proofs sound without a CSS engine. Accepted by vjeux, Dec 28 2026. DEC-6 puts them back in the plan as spec 022; this decision now holds only until spec 022's phases land.

### DEC-3 — The HTML parser in phase 1

vjeux, Dec 28 2026, on whether the parser should come earlier: "html parser, you design the plan, why do you ask me!?" Real apps start from an HTML page, React and other code set `innerHTML`, a parsed `<img>` or `<link>` starts loads that no-request properties must see, and the html5lib tests are a ready-made suite; a restricted subset would stop real pages with `unsupported`. Coordinator's decision, Dec 28 2026.

### DEC-4 — Origins in phase 2, requests always logged

The origin model (CORS, credentials, cookies, `postMessage` origins) comes in phase 2. Until then every request is logged as an effect whatever its origin, so a property that no request happens is never proved by a missing origin check. Coordinator's decision, Dec 28 2026.

### DEC-5 — Streams in phase 1

The Fetch standard defines bodies as streams, and Node's `fetch` and many packages use them, so the Streams standard comes with Fetch instead of after it. Coordinator's decision, Dec 28 2026.

### DEC-6 — The whole browser

vjeux, Dec 28 2026, after asking how much of the browser is in the plan and whether layout jank could be proved: "Okay please put the whole browser in the plan". The browser is split by how it is modeled: this spec is the host core; spec 022 adds style, layout and rendering, with jank and visual stability as observable effects; spec 023 adds graphics and media, with their APIs exact and the hardware as choices; spec 024 adds workers, storage, networking and devices, with the outside as choices and actions as effects, and an inventory so that no interface is forgotten. Each comes as milestones M9–M13 of spec 006. The cheap part of jank, forced synchronous layout as an effect, comes now in phase 1 (FR15), since it needs no layout engine. Coordinator's decision on the split and the order, Dec 28 2026. vjeux then widened it to the whole stack under the browser (spec 001 DEC-8): what needs no JavaScript is standalone sub-projects (spec 060), bound here by specs 023, 026, 027 and 029.

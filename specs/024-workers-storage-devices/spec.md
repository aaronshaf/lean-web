**ID**: `024-workers-storage-devices` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: web-apis · **Builds on**: spec 011, spec 014, spec 020

# Workers, storage, networking and device APIs

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Everything else a browser exposes to a page: workers and shared memory, the network beyond Fetch (WebSocket, WebTransport, WebRTC, EventSource), storage (IndexedDB, the Cache API, cookies), Web Crypto, files and the clipboard, and the APIs to devices and permissions. One rule covers them all: what comes from outside (a message, a sensor reading, a user's answer to a permission prompt, the other agent's next step) is a choice, and what the page does to the outside is an effect with its cause. With that, "this page never sends a WebSocket message because of a click before login", "the service worker never answers from the cache after logout" or "these two workers never race on this buffer" are properties like the north star's.

## Terms

- **Agent**: as ECMA-262 defines it (§9.7): an event loop with its own execution contexts. A window, each worker and each worklet is one; agents of one agent cluster can share memory.
- **Device input**: anything a device or the user provides outside the DOM's events: positions, orientations, sensor readings, media streams, files picked, clipboard contents, permission answers, gamepad state.
- **API inventory**: the list of every interface, attribute and operation the browsers expose, from the curated WebIDL of all web specifications (w3c/webref), pinned in `external.toml` (spec 003 FR7).

## Requirements

- **FR1 — Workers.** Dedicated workers, shared workers and service workers MUST be modeled as the HTML and Service Workers standards define them, each an agent with its own event loop (spec 020 FR5); which agent takes the next step MUST be an `interleave` choice (spec 014 FR3). Service workers MUST include registration, the update and lifecycle algorithms, `fetch` interception (whose requests stay effects, spec 020 FR8), `clients` and the Cache API. Worklets (audio, paint, layout) come with the specs that use them (spec 022, spec 023).
- **FR2 — Shared memory.** `SharedArrayBuffer` and `Atomics` across agents MUST follow ECMA-262's memory model (§29): the value a read of shared memory returns MUST be a choice among the values a valid execution allows, so the checker explores exactly the outcomes the model permits, data races included. Shared memory needs cross-origin isolation, so it comes after origins (spec 020 phase 2).
- **FR3 — Messaging.** `postMessage` between agents with structured serialization and transfer (`ArrayBuffer`, `MessagePort`, `OffscreenCanvas`, streams), `BroadcastChannel` and `MessageChannel` across agents MUST follow the HTML standard; delivery order follows the standard where it is fixed and is a choice where it is not.
- **FR4 — Networking.** `WebSocket` and `EventSource` MUST follow their WHATWG standards: opening logs a request effect (spec 020 FR8); each `send` logs a `send` effect (spec 014 FR5); incoming messages, close codes and errors are choices from the harness's server model. `WebTransport` (streams and datagrams) MUST follow the same split. `RTCPeerConnection` and data channels MUST follow WebRTC's state machine, with remote descriptions, ICE candidates and incoming media as choices and outgoing data as effects. The protocols below these APIs are spec 069's, and WebRTC's media is spec 027's.
- **FR5 — Storage.** IndexedDB MUST be complete as its standard defines it (databases, versions and upgrades, transactions and their scheduling, cursors, key ranges, the order of its events and requests), with writes logged as effects. The Cache API, `document.cookie` and the Cookie Store API (with origins, spec 020 phase 2), the Storage standard's buckets, `navigator.storage.estimate` and persistence (quotas as choices), and the origin private file system MUST follow their standards.
- **FR6 — Web Crypto.** `crypto.subtle` MUST follow the Web Cryptography standard: digests (SHA-1, the SHA-2 family) and HMAC computed exactly, AES and the elliptic-curve and RSA algorithms computed exactly as they are specified, key generation and the random parts of algorithms as `random` choices (spec 014 FR3), and errors exact. The algorithms are spec 063's.
- **FR7 — Files and clipboard.** `Blob`, `File`, `FileReader` and `FileList` MUST follow the File API exactly; files the user picks (input elements, drag and drop, the File System Access pickers) MUST be choices; the Clipboard API's reads MUST be choices and its writes effects; `navigator.share` MUST be an effect.
- **FR8 — Devices and permissions.** The Permissions API and every permission prompt MUST be choices. These APIs MUST have their state machines and errors exact, their device inputs as choices and their actions on the world as effects: Geolocation, device orientation and motion, the Generic Sensor APIs, Battery Status, Network Information, Screen Orientation, Screen Wake Lock, Vibration, Gamepad, `getUserMedia` and `getDisplayMedia`, Notifications and Push, Fullscreen, Pointer Lock, Web Locks, Payment Request, Web Authentication and Credential Management, WebUSB, Web Bluetooth, WebHID and Web Serial.
- **FR9 — Every interface accounted for.** `cargo xtask web-apis --inventory` MUST read the API inventory and print every interface with the spec that models it (spec 016, 017, 020, 022–024, 026, 027 or 029) and its state: modeled, or stopping as `unsupported` with its name (spec 004 FR17). No interface MAY be missing from the list, and a run that reaches one not modeled MUST stop with its name, never get a made-up answer (spec 002 FR13).
- **FR10 — Conformance.** These WPT directories MUST run under spec 004 FR2: `workers`, `service-workers`, `webmessaging`, `websockets`, `eventsource`, `webtransport`, `webrtc` (API parts), `IndexedDB`, `cookie-store`, `cookies`, `storage`, `fs`, `WebCryptoAPI`, `FileAPI`, `clipboard-apis`, `permissions`, `geolocation`, `orientation-event`, `generic-sensor`, `notifications`, `push-api`, `fullscreen`, `pointerlock`, `web-locks`, `payment-request`, `webauthn`, `credential-management`, `webusb`, `bluetooth`, `webhid`, `serial`, `gamepad`, `mediacapture-streams`; and test262's `Atomics` and memory model tests across agents.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `suite wpt/workers`, `suite wpt/service-workers`; `TODO agents_interleave_by_choice` | conformance, unit |
| FR2 | `TODO memory_model_litmus_cases` (the litmus tests of §29's examples, every allowed outcome found and no other); `suite test262/built-ins/Atomics` | unit, conformance |
| FR3 | `suite wpt/webmessaging`; `TODO transfer_detaches` | conformance, unit |
| FR4 | `suite wpt/websockets`, `suite wpt/eventsource`, `suite wpt/webtransport`; `TODO every_send_logs_an_effect` | conformance, unit |
| FR5 | `suite wpt/IndexedDB`, `suite wpt/storage`, `suite wpt/cookie-store` | conformance |
| FR6 | `suite wpt/WebCryptoAPI`; `TODO digests_exact` | conformance, unit |
| FR7 | `suite wpt/FileAPI`, `suite wpt/clipboard-apis` | conformance |
| FR8 | `TODO device_inputs_are_choices` (one case per API of FR8); `suite wpt/permissions` | unit, conformance |
| FR9 | `TODO xtask web-apis --inventory` (no interface without a spec) | integration |
| FR10 | `TODO xtask conformance wpt` over the directories of FR10 | conformance |

## Decision log

### DEC-1 — Devices as choices, actions as effects

vjeux, Dec 28 2026: "Okay please put the whole browser in the plan". Every API in this spec talks to something outside the page; modeling each outside thing (a server, a sensor, a user, another agent) as choices and each action as an effect with its cause is what spec 014 already does for the network, so these APIs need no new kind of reasoning, and proofs hold for every device and every server. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — An inventory, so nothing is forgotten

A browser exposes well over a thousand interfaces. The curated WebIDL of all web specifications gives the complete list, so each interface is either modeled by a named spec or stops by name; nothing gets an answer nobody specified. Coordinator's decision, Dec 28 2026.

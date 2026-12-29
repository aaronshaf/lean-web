**ID**: `024-workers-storage-devices` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: web-apis · **Builds on**: spec 011, spec 014, spec 020, spec 029, spec 063, spec 069

# Workers, storage, devices and the other web APIs

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Everything else a browser exposes to a page, whole: workers, worklets and service workers with their background APIs; shared memory; messaging; the network APIs beyond Fetch; storage of every kind; Web Crypto; files, the clipboard and sharing; permissions; sensors and devices with XR, MIDI, USB, Bluetooth, HID, serial and NFC; credentials and payments. One rule covers them all: what comes from outside (a message, a sensor reading, a device, a user's answer to a permission prompt, the other agent's next step, a random value) is a choice, and what the page does to the outside is an effect with its cause (spec 014). With that, "this page never sends a WebSocket message because of a click before login", "the service worker never answers from the cache after logout", "no device is opened without a granted permission" or "these two workers never race on this buffer" are properties the checker decides for every server, device and schedule.

## Scope

Each text at the version a version set pins (spec 003 FR7, FR12), transcribed into the notation where its license allows (spec 020 FR1). The curated WebIDL of all web specifications (w3c/webref) is the inventory of interfaces (FR14).

- **Workers and worklets:** HTML's dedicated and shared workers (global scopes, `importScripts`, module workers, lifetime, `WorkerNavigator`, `WorkerLocation`) and worklets (their global scopes and module loading); the audio, paint, layout and animation worklets come with spec 027 and spec 022.
- **Service workers and their APIs:** Service Workers (registration, scopes, the update, install and activate algorithms, `skipWaiting`, `clients.claim`, soft updates, the `fetch` event with `respondWith`, `waitUntil` and navigation preload, `Clients`, static routing with `addRoutes`, the Cache API); Background Fetch; Background Synchronization and Periodic Background Synchronization; the Push API; Notifications (the `Notification` interface and service worker notifications with actions); Content Index; Badging; Payment Handler.
- **Shared memory:** `SharedArrayBuffer` and `Atomics` across agents by ECMA-262's memory model (§29), with cross-origin isolation from spec 029.
- **Messaging:** HTML's structured serialization and transfer with every serializable and transferable type, `postMessage` between windows and workers, `MessageChannel` and `MessagePort`, and `BroadcastChannel`.
- **Network APIs:** the WebSockets standard (`WebSocket`, and `WebSocketStream` where a profile has it); HTML's `EventSource`; WebTransport (sessions, bidirectional and unidirectional streams, datagrams, statistics, congestion control as a choice); WebRTC's connection API (`RTCPeerConnection` with its signaling state machine, JSEP (RFC 9429) offers and answers, the ICE agent with `RTCIceTransport` and candidates, `RTCDtlsTransport`, `RTCCertificate`, `RTCSctpTransport` and data channels (RFC 8831, RFC 8832)), whose media is spec 027's and whose protocols are spec 069's.
- **Storage:** IndexedDB 3.0 whole (databases and versions, object stores, indexes, keys, key paths and key generators, transactions with their scheduling and auto-commit, requests and the order of their events, cursors, key ranges, `versionchange` and `blocked`, errors, values by structured serialization); HTML's Web Storage (`localStorage`, `sessionStorage`, `storage` events); cookies (RFC 6265bis's parsing and storage model with `SameSite` and partitioned cookies) through `document.cookie`; the Cookie Store API in windows and service workers; the Storage standard (buckets, quotas and persistence, `estimate`); Storage Buckets; the File System standard (the origin private file system with its handles, writable streams and synchronous access handles); File System Access (pickers and permissions); the Entries API; the Storage Access API (with spec 029's partitioning).
- **Web Crypto:** Web Cryptography's `SubtleCrypto` (`encrypt`, `decrypt`, `sign`, `verify`, `digest`, `generateKey`, `deriveKey`, `deriveBits`, `importKey`, `exportKey`, `wrapKey`, `unwrapKey`) with every algorithm (RSASSA-PKCS1-v1_5, RSA-PSS, RSA-OAEP, ECDSA, ECDH, Ed25519, X25519, and Ed448 and X448 where a profile has them, AES-CTR, AES-CBC, AES-GCM, AES-KW, HMAC, the SHA family, HKDF, PBKDF2), key formats (`raw`, `pkcs8`, `spki`, `jwk`), `getRandomValues` and `randomUUID`; the algorithms are spec 063's.
- **Files, clipboard and sharing:** the File API (`Blob`, `File`, `FileReader`, `FileReaderSync`, `FileList`, blob URLs with their origins and revocation); the Clipboard API and events (asynchronous reads and writes with `ClipboardItem`); Web Share; the Contact Picker; EyeDropper; Local Font Access; the Web App Manifest with its processing; Web Install, installed related apps and sub apps.
- **Permissions:** the Permissions API (`query`, state changes), the prompts of every API that asks, and the revocation and request proposals a profile ships; Permissions Policy is spec 029's.
- **Sensors and devices:** Geolocation; the Generic Sensor framework with Accelerometer, linear acceleration, gravity, Gyroscope, Magnetometer, absolute and relative orientation, ambient light, proximity and the geolocation sensor; device orientation and motion events; Battery Status; Network Information and Save-Data; Device Memory; Compute Pressure; CPU Performance (`navigator.cpuPerformance`, which the pinned Chromium exposes); Idle Detection; Device Posture; Screen Orientation; Screen Wake Lock; Vibration; Window Management with screen details; Virtual Keyboard; Keyboard Lock and Keyboard Map; Input Device Capabilities; the Ink API; the user-agent client hints API (`navigator.userAgentData`); the Presentation API; Gamepad; the WebXR Device API with its modules (sessions, reference spaces, frames, input sources, hit testing, anchors, layers, lighting, depth sensing, DOM overlays, as a profile ships them); Web MIDI; WebUSB; Web Bluetooth; WebHID; Web Serial; Web NFC.
- **Credentials and payments:** Credential Management (`get`, `create`, `store`, `preventSilentAccess`, password and federated credentials); Web Authentication Level 3 (creation and assertion with their options, client data, authenticator data and attestation formats, extensions); WebOTP; Payment Request (its state machine, payment method identifiers and manifests, `PaymentResponse`, merchant validation where a profile has it); Secure Payment Confirmation. FedCM and Digital Credentials are spec 029's.

The Fullscreen API, Pointer Lock and Web Locks, which this spec first listed, are spec 020's, with the DOM they act on.

## Terms

- **Agent**: as ECMA-262 defines it (§9.6): an event loop with its own execution contexts. A similar-origin window agent holds all the windows that can reach each other; a worker's global scope is alone in its agent, and each worklet global scope has one of its own. Agents are grouped into agent clusters (§9.7): dedicated workers and worklets are in the cluster of whoever created them, shared and service workers are not in the page's; only agents of one cluster can share memory, and only dedicated and shared worker agents can block (their [[CanBlock]] is true; `Atomics.wait` throws in a window, a service worker or a worklet).
- **Device input**: anything a device or the user provides outside the DOM's events: positions, orientations, sensor readings, XR poses, MIDI messages, files picked, clipboard contents, permission answers, gamepad state, an authenticator's answers.
- **API inventory**: the list of every interface, attribute and operation the browsers expose, from w3c/webref, pinned in `external.toml` (spec 003 FR7).

## Requirements

### Agents and messaging

- **FR1 — Workers and worklets.** Dedicated and shared workers MUST be modeled as HTML defines them, each an agent with its own event loop (spec 020 FR5), with their creation, module and classic scripts, `importScripts`, errors and `error` events, termination and lifetime with their owners; which agent takes the next step MUST be an `interleave` choice (spec 014 FR3). Worklets MUST follow HTML's worklet algorithms, with their global scopes created as the text allows (how many and when as choices).
- **FR2 — Service workers.** Registration and its scope rules, the update algorithm with byte-for-byte comparison and its cache mode, installation, activation and their events with `waitUntil`, `skipWaiting`, `clients.claim`, termination as a choice, the `fetch` event for navigations and subresources with `respondWith`, navigation preload and static routing, `Clients` and `Client` with `postMessage`, and the Cache API (matching with its options, `put`, `add`, `addAll`, `delete`, `keys`) MUST follow Service Workers; every request a service worker makes MUST stay an effect (spec 020 FR8) whose cause leads back to an event dispatched to the worker or to the evaluation of its script. Background Fetch, the two background synchronizations, Push (subscriptions with their keys from spec 063, `push` events with data as choices), Notifications (permission, creation, `show`, `click` and `close` events, actions), Content Index, Badging and Payment Handler MUST follow their texts, with the times the browser chooses to run them as choices.
- **FR3 — Shared memory.** `SharedArrayBuffer` and `Atomics` across agents MUST follow ECMA-262's memory model (§29): the value a read of shared memory returns MUST be a choice among the values a valid execution allows, so the checker explores exactly the outcomes the model permits, data races included. Since the model also lets a racing read see a write that another agent makes later in the run (load buffering), the choice cannot be made among the writes so far: it MUST be checked once the candidate execution is complete, as spec 013 DEC-2 has it. Litmus tests of our own (message passing, store buffering, load buffering, coherence, tearing), each with the outcomes §29 allows, MUST check the model and the browsers' outcomes, since test262's `Atomics` tests hardly show weak behavior. Without cross-origin isolation (spec 029), HTML removes the global `SharedArrayBuffer` but the constructor stays reachable (through `WebAssembly.Memory`), and serializing a shared buffer throws a `DataCloneError`, so no two agents share a data block.
- **FR4 — Messaging.** Structured serialization and transfer of every type the texts make serializable or transferable (with errors for the others), `structuredClone()`, `messageerror` events (also for a message whose shared memory cannot cross agent clusters), `postMessage` between windows (with target origins) and to and from workers, `MessageChannel`, `MessagePort` with its `start`, closing and `close` event, and `BroadcastChannel` with its storage partitioning MUST follow HTML; delivery order follows the text where it is fixed and is a choice where it is not.

### Network APIs

- **FR5 — WebSocket, EventSource, WebTransport.** Opening logs a request effect (spec 020 FR8) through spec 069's handshakes; each `send` logs a `send` effect (spec 014 FR5); incoming messages, close codes, errors and reconnection delays (for `EventSource`, with its `retry` field and event stream parsing) are choices from the harness's server model; buffered amounts, binary types and close handshakes MUST follow their texts. WebTransport's sessions, streams, datagrams, statistics and close MUST follow the same split.
- **FR6 — WebRTC's connection API.** `RTCPeerConnection`'s signaling, ICE gathering, ICE connection and connection state machines, `createOffer`, `createAnswer`, `setLocalDescription` and `setRemoteDescription` by JSEP with the operations chain, `addIceCandidate`, `restartIce`, negotiation-needed, certificates, data channels with their reliability options and buffered amounts, and the transports' state, MUST follow WebRTC, with remote descriptions, candidates and the remote peer's behavior as choices and outgoing data as effects.

### Storage

- **FR7 — IndexedDB.** Every algorithm of IndexedDB 3.0 MUST be transcribed and executed: opening and upgrading with `versionchange` and `blocked`, deleting databases, object stores and indexes with key paths and generators, transactions with their modes, durability hints, scopes, scheduling (§2.7.2: a transaction does not start while an earlier unfinished one has an overlapping scope, unless both are read-only), `commit()`, lifetime and auto-commit, requests with their results and the order of `success`, `error`, `complete` and `abort` events, cursors in every direction with `continue`, `continuePrimaryKey` and `advance`, key ranges, key comparison and `cmp()`, `count()`, `getAll`, `getAllKeys` and `getAllRecords()`, `databases()`, and errors by name; every write MUST be an effect; quota errors are choices where the text allows them.
- **FR8 — Cookies and Web Storage.** `document.cookie` reading and writing by RFC 6265bis's storage model (domains, paths, expiry, `Secure`, `HttpOnly` hidden from scripts, `SameSite`, partitioned cookies, the cookie limits) and the Cookie Store API (`get`, `getAll`, `set`, `delete`, change events in windows and service workers) MUST be exact; `localStorage` and `sessionStorage` with their quotas and `storage` events delivered to the other documents of the origin MUST follow HTML.
- **FR9 — Buckets, files and access.** The Storage standard's buckets, `estimate` and `persist` (quota and persistence answers as choices), Storage Buckets, the origin private file system (handles, `getFile`, writable streams, synchronous access handles with their locks), File System Access's pickers (the files and directories picked as choices) and permissions, the Entries API, and the Storage Access API (`hasStorageAccess`, `requestStorageAccess` with user activation, per spec 029's partitioning) MUST follow their texts.

### Crypto, files, permissions

- **FR10 — Web Crypto.** Every method and algorithm of the Scope MUST follow Web Cryptography's normalization of algorithm names and parameters, key usages and extractability, the formats and their errors, with the results computed exactly by spec 063 and every random value (`getRandomValues`, `randomUUID`, key generation, the random parts of algorithms) a `random` choice (spec 014 FR3).
- **FR11 — Files, clipboard and sharing.** These MUST be modeled as their texts define them: the File API exactly (slicing, types, reading in every format with its events, blob URLs and their lifetime); files the user picks (inputs, drag and drop, pickers) as choices; the Clipboard API's reads as choices and writes as effects, with its permissions and user activation; Web Share, the Contact Picker, EyeDropper and Local Font Access with their answers as choices and their actions as effects; and the Web App Manifest's processing exact, with installation as an effect.
- **FR12 — Permissions.** `navigator.permissions.query` with its states and `change` events, and every prompt of every API in this spec as a choice of the user, MUST follow the Permissions standard; no API MAY act on a device, a file or a credential without a granted permission where its text requires one.

### Devices, credentials, payments

- **FR13 — Sensors, devices and credentials.** Each API of the Scope's sensors, devices, credentials and payments MUST have its state machine, its options' validation and its errors exact, its device inputs as choices, and its actions on the world as effects: sensor activation, frequencies and readings (with the Generic Sensor framework's reading algorithms); geolocation's positions, watches and errors; XR sessions with their modes, reference spaces, poses per frame tied to rendering (spec 026), input sources and the modules a profile ships; MIDI ports and messages with the sysex permission; USB, Bluetooth (GATT), HID, serial and NFC devices chosen by the user, with every transfer an effect; WebAuthn's options, client data and authenticator data built and checked exactly (signatures through spec 063), with authenticators modeled as choices like WebDriver's virtual authenticators; Credential Management and WebOTP; Payment Request's state machine with `show`, `abort`, `canMakePayment` and the payment app's answers as choices; Secure Payment Confirmation.

### Inventory, profiles, order, checks and proofs

- **FR14 — Every interface accounted for.** `cargo xtask web-apis --inventory` MUST read the API inventory and print every interface with the spec that models it (spec 016, 017, 020, 022 to 024, 026, 027 or 029) and its state: modeled, or stopping as `unsupported` with its name (spec 004 FR17). No interface MAY be missing from the list, and a run that reaches one not modeled MUST stop with its name, never get a made-up answer (spec 002 FR13).
- **FR15 — Profiles.** Each browser profile MUST state, checked by running its browser on the pinned build and platform: which of these APIs it exposes (many are absent on Linux or in headless mode), the default answers of its permission prompts under automation, its quotas, its limits on workers and connections, and its virtual devices for testing.
- **FR16 — Order of work.** *(review)* Phase 1 (spec 006 M10): FR1, FR4, FR5 for `WebSocket` and `EventSource`, FR8, FR10 and FR11 for the File API. Phase 2: FR2, FR3, FR7, FR9, FR12. Phase 3: FR6, FR13 and the rest of FR11. Until an API is on `main`, its interfaces MUST stop as `unsupported` with their names (FR14). Its phases are checkpoints of completeness, not a schedule: once this subsystem has its agent, every phase is worked on in bulk, by construct, until the subsystem is complete, and spec 004 FR25 counts each (spec 002 FR18, spec 006 DEC-8, DEC-9).
- **FR17 — Conformance.** These WPT directories MUST run under spec 004 FR2, each checked to exist at the pinned commit: `ai` (FR19, in the profiles that have the APIs), `workers`, `worklets`, `service-workers`, `html/infrastructure/safe-passing-of-structured-data` (with `shared-array-buffers`), `wasm/serialization`, `background-fetch`, `background-sync`, `periodic-background-sync`, `push-api`, `notifications`, `content-index`, `badging`, `web-based-payment-handler`, `webmessaging`, `websockets`, `eventsource`, `webtransport`, `webrtc` (the connection API), `IndexedDB`, `webstorage`, `cookies`, `cookiestore`, `storage`, `fs`, `file-system-access`, `entries-api`, `storage-access-api`, `WebCryptoAPI`, `FileAPI`, `clipboard-apis`, `web-share`, `contacts`, `eyedropper`, `font-access`, `appmanifest`, `web-install`, `installedapp`, `subapps`, `permissions`, `permissions-request`, `permissions-revoke`, `geolocation`, `generic-sensor`, `accelerometer`, `gyroscope`, `magnetometer`, `orientation-sensor`, `ambient-light`, `proximity`, `geolocation-sensor`, `orientation-event`, `battery-status`, `netinfo`, `savedata`, `device-memory`, `compute-pressure`, `cpu-performance`, `idle-detection`, `device-posture`, `screen-orientation`, `screen-wake-lock`, `vibration`, `screen-details`, `window-management`, `virtual-keyboard`, `keyboard-lock`, `keyboard-map`, `input-device-capabilities`, `delegated-ink`, `ua-client-hints`, `presentation-api`, `gamepad`, `webxr`, `webmidi`, `webusb`, `bluetooth`, `webhid`, `serial`, `web-nfc`, `credential-management`, `webauthn`, `web-otp`, `payment-request`, `payment-method-basic-card`, `payment-method-id`, `payment-method-manifest`, `merchant-validation`, `secure-payment-confirmation`; and test262's `Atomics` and memory model tests across agents.
- **FR18 — Theorems.** These MUST be proved:
  - `no_sharing_without_isolation`: without cross-origin isolation, no two agents hold a shared buffer with the same data block;
  - `idb_overlapping_scopes_wait`: no IndexedDB transaction starts while an earlier unfinished one has an overlapping scope, unless both are read-only, and of two with overlapping scopes that are not both read-only, the one created first starts first (two read-only ones have no order, §2.7.2);
  - `sw_requests_attributed`: every request a service worker makes is an effect whose cause leads back to an event dispatched to the worker or to the evaluation of its script;
  - `storage_event_elsewhere`: a `storage` event is never fired in the document whose change caused it;
  - `random_only_from_choices`: every random value Web Crypto returns comes from a `random` choice;
  - `devices_need_permission`: no device effect (sensor activation, device transfer, XR session, MIDI output) happens without a granted permission choice where the API's text requires one.


### On-device models

- **FR19 — The built-in AI APIs.** The APIs a pinned browser exposes for its on-device language models MUST be modeled in that browser's profile only, checked by running it (FR15): Chromium 159 exposes `Translator`, `LanguageDetector`, `Summarizer` and the Prompt API's `LanguageModel`, in windows only and not in workers, and does not expose `Writer`, `Rewriter`, `Proofreader`, `SemanticEmbedder` or `DecisionModel`, which WPT's `ai` directory also tests. Each MUST follow its pinned draft (WICG's Translator and Language Detector APIs, Writing Assistance APIs, Prompt API): `availability()` with its states (unavailable, downloadable, downloading, available), `create()` with its options, the download's progress events through `monitor`, the transient user activation that starting a download needs, abort signals and `destroy()`, input quotas for the translator, the detector and the summarizer (`inputQuota`, `measureInputUsage()`), the context of a `LanguageModel` session instead (`contextWindow`, `contextUsage`, `measureContextUsage()` and the `contextoverflow` event), the streaming forms as streams (spec 020 FR9), the permissions policy features that gate them (`translator`, `language-detector`, `summarizer` and `language-model`), and every error the drafts name. What a model answers (a translation, a language detected with its confidence, a summary, a reply to a prompt) MUST be a choice from a domain the harness sets, as spelling results are (spec 020 FR17), and so MUST whether a model is available; starting a download MUST be an effect.
## The shape in Lean

```lean
namespace Web.Apis

/-- An agent: its event loop, its realm, and its memory view; the checker interleaves agents (spec 014 FR3). -/
structure Agent where (loop : EventLoop) (realm : Realm) (cluster : ClusterId)

namespace IndexedDB
  structure Transaction where (scope : List StoreName) (mode : Mode) (state : TxState) (requests : List Request)
  /-- Which transactions may start now: none while an earlier unfinished one has an overlapping scope, unless both are read-only (§2.7.2). -/
  def runnable : List Transaction → List Transaction
end IndexedDB

inductive Permission where | granted | denied | prompt
/-- A device input is a choice; an action on a device is an effect with its cause. -/
structure DeviceInput where (api : ApiName) (value : DeviceValue)

theorem no_sharing_without_isolation (s : State) (a b : Agent) (h : a ≠ b) :
    ¬ s.crossOriginIsolated a.cluster → ∀ block, ¬ (s.holds a block ∧ s.holds b block)
```

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO suite wpt/workers`, `TODO suite wpt/worklets` | conformance |
| FR2 | `TODO suite wpt/service-workers`, `TODO suite wpt/push-api`, `TODO suite wpt/notifications`; `TODO theorem Web.Apis.sw_requests_attributed` | conformance, proof |
| FR3 | `TODO suite test262` (`Atomics` across agents); `TODO memory_model_litmus` (message passing, store and load buffering, coherence, tearing, against §29 and the browsers); `TODO theorem Web.Apis.no_sharing_without_isolation` | conformance, unit, proof |
| FR4 | `TODO suite wpt/webmessaging`, `TODO suite wpt/html/infrastructure/safe-passing-of-structured-data`, `TODO suite wpt/wasm/serialization` | conformance |
| FR5 | `TODO suite wpt/websockets`, `TODO suite wpt/eventsource`, `TODO suite wpt/webtransport` | conformance |
| FR6 | `TODO suite wpt/webrtc` (the connection API) | conformance |
| FR7 | `TODO suite wpt/IndexedDB`; `TODO theorem Web.Apis.idb_overlapping_scopes_wait` | conformance, proof |
| FR8 | `TODO suite wpt/cookies`, `TODO suite wpt/cookiestore`, `TODO suite wpt/webstorage`; `TODO theorem Web.Apis.storage_event_elsewhere` | conformance, proof |
| FR9 | `TODO suite wpt/storage`, `TODO suite wpt/fs`, `TODO suite wpt/storage-access-api` | conformance |
| FR10 | `TODO suite wpt/WebCryptoAPI`; `TODO theorem Web.Apis.random_only_from_choices` | conformance, proof |
| FR11 | `TODO suite wpt/FileAPI`, `TODO suite wpt/clipboard-apis`, `TODO suite wpt/appmanifest` | conformance |
| FR12 | `TODO suite wpt/permissions`; `TODO theorem Web.Apis.devices_need_permission` | conformance, proof |
| FR13 | `TODO suite wpt/generic-sensor`, `TODO suite wpt/webxr`, `TODO suite wpt/webauthn`, `TODO suite wpt/payment-request` | conformance |
| FR14 | `TODO xtask web-apis --inventory` (no interface missing) | integration |
| FR15 | `TODO profiles_expose_their_apis` (each browser run on the pinned build) | differential |
| FR16 | `review: phase order; unmodeled interfaces stop by name` | review |
| FR17 | `TODO xtask conformance wpt` (FR17's directories) | conformance |
| FR18 | `TODO theorem Web.Apis.no_sharing_without_isolation`, `TODO theorem Web.Apis.idb_overlapping_scopes_wait`, `TODO theorem Web.Apis.sw_requests_attributed`, `TODO theorem Web.Apis.storage_event_elsewhere`, `TODO theorem Web.Apis.random_only_from_choices`, `TODO theorem Web.Apis.devices_need_permission` | proof |
| FR19 | `TODO suite wpt/ai` (Chromium's profile); `TODO model_answers_are_choices`; `TODO model_download_is_an_effect` | conformance, unit |

## Decision log

### DEC-1 — Devices as choices, actions as effects

vjeux, Dec 28 2026: "Okay please put the whole browser in the plan". Every API in this spec talks to something outside the page; modeling each outside thing (a server, a sensor, a user, another agent) as choices and each action as an effect with its cause is what spec 014 already does for the network, so these APIs need no new kind of reasoning, and proofs hold for every device and every server. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — An inventory, so nothing is forgotten

A browser exposes well over a thousand interfaces. The curated WebIDL of all web specifications gives the complete list, so each interface is either modeled by a named spec or stops by name; nothing gets an answer nobody specified. Coordinator's decision, Dec 28 2026.

### DEC-3 — Exhaustive, by the texts and WPT's directories

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." This spec now names every API of its area with its algorithms, from the tooling lane's map of the WPT directories no spec named; WebXR and Web MIDI join it, the Fullscreen API, Pointer Lock and Web Locks move to spec 020, and `cookiestore` is the directory's real name. Every directory of FR17 was checked to exist at WPT's head on Dec 28 2026. Coordinator's decision, Dec 28 2026.

### DEC-4 — The built-in AI APIs, as Chromium ships them

vjeux, Dec 28 2026, 18:22 Paris: "Are we missing any subsystem from the web ecosystem stack?" Running the pinned Chromium 159 showed `Translator`, `LanguageDetector`, `Summarizer` and `LanguageModel` exposed to pages, and `navigator.cpuPerformance`, though spec 020 had filed WPT's `ai` and `cpu-performance` directories as proposals that no browser ships. By vjeux's rule that each browser profile does what its browser does, they are modeled in Chromium's profile (FR19, FR13), with the models' answers as choices, since no text defines them. Coordinator's decision, Dec 28 2026.

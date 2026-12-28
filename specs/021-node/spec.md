**ID**: `021-node` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: node-modules, node-runtime · **Builds on**: spec 011, spec 014, spec 020

# Node

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Node as a host (spec 014): module loading for CommonJS and ES modules, Node's event loop with `process.nextTick` and `setImmediate`, `process`, timers, events, `Buffer`, and the file system, network and child processes as effects whose results are choices. It lets server code, command-line tools, libraries and their test suites run on the semantics.

Node has no formal standard. Its reference is a Node release, the latest published by default: its documentation says what is intended, its behavior and its own test suite say what is true, and differences are bugs unless listed in DIFFERENCES.md.

## Terms

- **Node release**: the release the version set names, the latest published stable release by default (spec 003 FR7, FR12); its documentation, its `lib/` sources (for reading only, never ported: spec 001 DEC-6) and its tests. Several releases can be kept side by side (FR14).
- **Virtual file system**: the file system state a harness gives (paths, contents, permissions), changed by the program's writes.
- **Phase**: a stage of the libuv loop as Node documents it: timers, pending callbacks, idle/prepare, poll, check, close callbacks.

## Requirements

- **FR1 — The reference.** *(review)* Node's behavior MUST be taken from the Node release's documentation and checked against the release itself (FR11, FR12). Where documentation and behavior disagree, behavior wins and the case is written in `docs/node-notes.md`.
- **FR2 — Module resolution.** Node's resolution algorithms MUST be implemented as Node documents them: `require` resolution (relative paths, `node_modules` lookup, `index` and extension probing, `package.json` `main`), the ES module resolver (`ESM_RESOLVE`, `PACKAGE_RESOLVE`, `exports` and `imports` with conditions `node`, `import`, `require`, `default`, `module-sync` where the Node release has it), `node:` built-in specifiers, and `package.json` `type`.
- **FR3 — Module loading.** CommonJS MUST load with Node's wrapper semantics (`module`, `exports`, `require`, `__filename`, `__dirname`, the cache, cycles returning partial exports, JSON files); ES modules MUST load through ECMA-262's module records with Node's host hooks (spec 014 FR1), including top-level await and `import.meta` (`url`, `filename`, `dirname`, `resolve`); interop MUST follow the Node release (`import` of CommonJS through `module.exports` with named-export detection by the documented lexer rules; `require` of ES modules where the Node release supports it).
- **FR4 — TypeScript files.** Files Node runs with its built-in type stripping (erasable TypeScript syntax) MUST behave as in the Node release; other TypeScript goes through the front end (spec 040).
- **FR5 — The event loop.** Node's loop MUST be modeled with its phases, the `process.nextTick` queue drained before promise jobs after each callback, promise jobs after it, `setImmediate` in the check phase, timers in the timers phase, I/O callbacks when their results are chosen (spec 014 FR3: `io`), and `ref`/`unref` deciding when the process exits. Where Node's order is not fixed (for example a `setTimeout(fn, 0)` and a `setImmediate` scheduled from the main module), the order MUST be a choice, not a guess.
- **FR6 — File system.** `fs` (callback, synchronous and promise forms), `fs/promises` and `path` MUST operate on the virtual file system: reads return its contents, writes change it and log `fsChange` effects (spec 014 FR5), errors (`ENOENT`, `EACCES`, `EEXIST`, …) follow from its state, and the order in which concurrent operations complete is a choice. Watching (`fs.watch`) is phase 2.
- **FR7 — Network.** `http`, `https`, `net` and `fetch` (Node's undici-based global) MUST log `request` effects for outgoing requests and connections, with responses as choices from the harness's server model; incoming connections and requests to a listening server MUST be `io` choices from the harness's client model. TLS details are not modeled: `https` behaves as `http` with a scheme.
- **FR8 — process and os.** These MUST be present: `process.argv`, `env`, `cwd`, `exit`, `exitCode`, `on('exit')`, `nextTick`, `hrtime`, `memoryUsage` (choice), `platform` and `arch` (profile), `stdout`/`stderr` writes (effects), `stdin` (choices), signals (`process.on('SIGINT')`, choices); `os` values from the profile.
- **FR9 — Built-in modules, phase 1.** These MUST be present, each in the phase it names (phase 1 where none is named): `events` (`EventEmitter` with its ordering and error semantics), `buffer` (`Buffer` over `Uint8Array`, encodings), `util` (`inspect` as the Node release formats values, `promisify`, `types`), `timers` and `timers/promises`, `assert` (with Node's error messages), `url`, `querystring`, `string_decoder`, `crypto` (`randomBytes`, `randomUUID` as choices; hashes and HMAC for SHA-1, SHA-2 family and MD5 computed exactly; ciphers phase 3), `worker_threads` phase 3, `child_process` as effects with chosen results phase 2, `stream` in phase 1 (DEC-4), `zlib` phase 3.
- **FR10 — Globals.** The globals the Node release defines (`globalThis`, `queueMicrotask`, `structuredClone`, `URL`, `URLSearchParams`, `TextEncoder`/`TextDecoder`, `AbortController`, `EventTarget`, `Event`, `fetch`, `Request`, `Response`, `Headers`, `performance.now`, `setTimeout` and friends, `console`) MUST reuse the web platform's transcribed algorithms where Node implements the same standard (spec 020), with Node's differences (for example `fetch` without CORS, credentials modes or a cookie store, and with headers browsers forbid) as parameters of the environment, never as a second copy of an algorithm.
- **FR11 — Node's tests in scope.** The files of Node's `test/parallel`, `test/es-module` and `test/sequential` whose names start with the modules of phase 1 (`test-module-*`, `test-require-*`, `test-esm-*`, `test-timers-*`, `test-next-tick-*`, `test-process-*`, `test-event-emitter-*`, `test-buffer-*`, `test-fs-*` without real devices, `test-path-*`, `test-url-*`, `test-util-*`, `test-assert-*`, `test-crypto-hash*`, `test-crypto-random*`, `test-http-*` with the server model) MUST run under spec 004 FR3 with expectations.
- **FR12 — Differential against Node.** `cargo xtask differential node --env` MUST run generated Node programs (module graphs, timers, `nextTick`, promises, file system scripts) on the semantics and on the Node release, comparing outputs, effects, final file system and exit code, with open orders (FR5) fixed to what the real run did, read back from its event order.
- **FR13 — The npm corpus.** The packages spec 004 DEC-4 picks, at their latest published versions, MUST have their test suites run on the Node environment in the cycle, each with expectations, as the end-to-end check that real code runs.
- **FR14 — Release records.** Behavior that differs between Node releases MUST be a field of one record, `Node.Release` (for example: whether `require` of ES modules is supported, which resolution conditions exist, which experimental features are on by default, how `util.inspect` formats values), with one value per kept release and a test per field per release. Code MUST read these fields instead of comparing version numbers (spec 003 FR13).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `review: docs/node-notes.md` | review |
| FR2 | `suite node/test/parallel/test-require-*`, `suite node/test/es-module`; `TODO resolution_fixtures` | conformance, unit |
| FR3 | `suite node/test/parallel/test-module-*`, `suite node/test/es-module` | conformance |
| FR4 | `TODO strip_types_matches_node` | differential |
| FR5 | `suite node/test/parallel/test-timers-*`, `suite node/test/parallel/test-next-tick-*`; `TODO immediate_vs_timeout_is_choice` | conformance, unit |
| FR6 | `suite node/test/parallel/test-fs-*` | conformance |
| FR7 | `suite node/test/parallel/test-http-*` (with the server model) | conformance |
| FR8 | `suite node/test/parallel/test-process-*` | conformance |
| FR9 | `suite node/test/parallel/test-{event-emitter,buffer,util,assert,crypto-hash,crypto-random}-*` | conformance |
| FR10 | `TODO globals_match_pinned_release` (names and property descriptors of `globalThis`) | differential |
| FR11 | `TODO xtask conformance node` | conformance |
| FR12 | `TODO xtask differential node --env` | differential |
| FR13 | `TODO xtask conformance npm` | conformance |
| FR14 | `TODO release_record_fields_tested` (each field has a test for each kept release) | unit |

## Decision log

### DEC-1 — A Node release is the reference

With no formal standard, the only defensible reference is a concrete release, tested against: its documentation for intent, its behavior for truth. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Reuse the web platform's algorithms

Node implements these web standards itself and runs the web platform tests for several of them: `URL` and `URLSearchParams` (URL), `TextEncoder` and `TextDecoder` (Encoding), `fetch` and its classes (Fetch, through undici, without CORS or a cookie store), `EventTarget`, `Event` and `AbortController` (DOM), Web Streams, `structuredClone`, `MessageChannel` and `BroadcastChannel` (HTML), `Blob`, `WebSocket`. The Node environment reuses the transcribed algorithms of spec 020 instead of a second copy (spec 002 FR6), with Node's differences as parameters (FR10). Accepted by vjeux, Dec 28 2026.

### DEC-3 — The latest published release, others side by side

vjeux, Dec 28 2026: "pins: let's use the latest published version for each. Can we make it modular so that different versions can be swapped easily?" The default is the latest published stable release; other releases are kept as release records (FR14) and chosen by a version set.

### DEC-4 — `stream` in phase 1

Many packages and Node's own `fetch` depend on streams, and the web Streams standard is in phase 1 anyway (spec 020 DEC-5). Coordinator's decision, Dec 28 2026.

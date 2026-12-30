**ID**: `029-security-policies` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: security · **Builds on**: spec 014, spec 016, spec 020, spec 024, spec 063, spec 069

# Security and privacy policies

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Everything a browser applies to decide what a page may do, load, send, read or embed, apart from the origin checks of CORS that spec 020's phase 2 owns: Content Security Policy and Trusted Types, Permissions Policy, iframe sandboxing and user activation, Referrer Policy, Mixed Content and the upgrades to HTTPS, HSTS, Subresource Integrity, Fetch Metadata and the response checks of Fetch (`Cross-Origin-Resource-Policy`, `nosniff`, Opaque Response Blocking, bad ports, Local Network Access), the cross-origin policies and isolation of HTML, `X-Frame-Options`, Document Policy, Reporting and Network Error Logging, `Clear-Site-Data`, Client Hints, the partitioning of storage, cookies and network state, the Storage Access API, the identity and credential APIs that browsers gate (FedCM, Digital Credentials, Device Bound Session Credentials), Global Privacy Control and bounce-tracking mitigations, and the features a single engine ships (fenced frames, Private State Tokens, Private Click Measurement, signed exchanges and Web Bundles, connection allowlists). Their standards are algorithms, so they are transcribed like spec 020's (spec 020 FR1). Every check that stops something logs a blocked effect with its cause (FR3), so "this page's policy blocks every inline script" or "no request of this page carries a referrer to another site" is a property that can be checked and proved. What a policy leaves to the user agent (a feature's default, a timeout, a classifier) is a parameter of each browser's profile, checked by running it (spec 002 FR1, spec 001 FR13).

## Scope

The standards, each at the version a version set pins (spec 003 FR7, FR12), transcribed in `spec-data/<standard>/<version>/`:

- **Content Security Policy Level 3** (W3C): §2 Framework (infrastructure, policies, directives, source lists, violations), §3 policy delivery, §4 integrations (Fetch §4.1, HTML §4.2, WebRTC §4.3, ECMAScript §4.4, WebAssembly §4.5), §5 reporting, §6 directives (§6.1.1 to §6.1.15: `child-src`, `connect-src`, `default-src`, `font-src`, `frame-src`, `img-src`, `manifest-src`, `media-src`, `object-src`, `script-src`, `script-src-elem`, `script-src-attr`, `style-src`, `style-src-elem`, `style-src-attr`; §6.2 `webrtc`, `worker-src`; §6.3 `base-uri`, `sandbox`; §6.4 `form-action`, `frame-ancestors`; §6.5 `report-uri`, `report-to`; §6.6 the directives other documents define; §6.7 matching algorithms; §6.8 directive algorithms), and its IANA registrations of `Content-Security-Policy` and `Content-Security-Policy-Report-Only`.
- **Trusted Types** (W3C): §2 (injection sinks, the four trusted types with `TrustedHTMLParserOptions`, policies and the factory, the default policy), §3.1 to §3.10 (every algorithm), §4 integration with HTML and with CSP (`require-trusted-types-for`, `trusted-types`).
- **Permissions Policy** (W3C): §4 framework (policy-controlled features, policies, inherited, header and container policies, directives, allowlists, default allowlists), §5 serialization, §6 delivery (`Permissions-Policy`, the `allow` attribute, the legacy attributes), §7 introspection from scripts, §8 reporting (`Permissions-Policy-Report-Only`), §9.1 to §9.15 (every algorithm), §10 changes to HTML; and every policy-controlled feature that another standard of this project registers, with its default allowlist.
- **HTML's** sandboxing (the `sandbox` attribute and its flags, the sandboxed origin browsing context flag and the others), user activation (sticky and transient activation, activation-triggering input events, consumption, the APIs it gates), "allowed to use", the cross-origin opener policies, the cross-origin embedder policies (`require-corp`, `credentialless`), cross-origin isolation and `crossOriginIsolated`, origin-keyed agent clusters (`Origin-Agent-Cluster`), credentialless iframes, the `X-Frame-Options` header, and secure contexts as they decide these.
- **Document-Isolation-Policy** (WICG), **Referrer Policy** (W3C, every policy, delivery by header, `meta` and attributes, integration with Fetch, HTML and CSS, §8's algorithms), **Mixed Content Level 2** (W3C: upgradeable and blockable content, §4's algorithms, the modifications of Fetch and HTML), **Upgrade Insecure Requests** (W3C), Fetch's **HTTPS upgrade** steps, **HSTS** (RFC 6797) with each profile's preload list.
- **Subresource Integrity** (W3C): integrity metadata, the hash functions (through spec 063), response verification, the `integrity` attribute, the `integrity` link processing option, violations, and `Integrity-Policy`.
- **Fetch Metadata Request Headers** (W3C): `Sec-Fetch-Dest`, `Sec-Fetch-Mode`, `Sec-Fetch-Site`, `Sec-Fetch-User`.
- **Fetch's** security checks: `Cross-Origin-Resource-Policy`, `X-Content-Type-Options: nosniff` and "should response be blocked due to its MIME type", Opaque Response Blocking (and the older CORB where a profile still has it), bad ports, and **Local Network Access** (WICG: address spaces, local network requests, the permission, the integrations with Fetch, Mixed Content, WebSockets, WebTransport, HTML and workers).
- **Document Policy** (WICG): framework, configuration points, required policies, reporting, delivery (`Document-Policy`, `Require-Document-Policy`, the `policy` attribute), §9's algorithms.
- **Reporting API** (W3C: the generic framework, `Reporting-Endpoints`, report generation and delivery, `ReportingObserver`, and every report type of this project's standards: CSP, Permissions Policy, Document Policy, COOP, COEP, integrity, deprecation, intervention), **Network Error Logging** (W3C: policies, sampling, the policy cache, report delivery, the network error types) and the legacy `Report-To` header where a profile has it.
- **Clear Site Data** (W3C): the header and every type it clears.
- **Client Hints Infrastructure** (WICG: the client hints set, the `Accept-CH` cache, `Critical-CH`, delegation, the `ACCEPT_CH` frame of HTTP/2 and HTTP/3, the low-entropy table, the permissions policy integration), **User-Agent Client Hints** (every `Sec-CH-UA-*` field, `navigator.userAgentData` and its processing model), and the other hints of RFC 8942 and their standards (device memory, viewport width, DPR, `Save-Data`, network information hints, user preference media features).
- **Partitioning:** the Storage standard's storage keys and buckets, partitioned cookies (`Partitioned`, spec 069 FR7), and each browser's partitioning of storage, cookies, the HTTP cache, connections, service workers, BroadcastChannel and blob URLs; the **Storage Access API** (W3C: `requestStorageAccess`, `hasStorageAccess`, and their permission).
- **Identity and credentials that browsers gate:** **FedCM** (W3C), **Digital Credentials** (W3C), **Device Bound Session Credentials** (W3C).
- **Privacy signals and mitigations:** **Global Privacy Control** (`Sec-GPC`, `navigator.globalPrivacyControl`), and bounce-tracking mitigations as each profile does them.
- **Features one engine ships, behind version sets** (FR19): fenced frames (`fenced-frame`), Private State Tokens, Private Click Measurement and Attribution Reporting, signed exchanges, Web Bundles, connection allowlists.
- **From the inventory of what browsers ship (spec 020 DEC-10):** the Login Status API; Content Security Policy: Embedded Enforcement; Iframe credentialless; Extending Storage Access API (SAA) to non-cookie storage; Storage Access Headers; Navigational-Tracking Mitigations; the Private State Token API; User Preference Media Features Client Hints Headers; Responsive Image Client Hints; the Permissions Registry; and the reports of Deprecation Reporting and Intervention Reporting.

## Terms

- **Blocked effect**: the effect `blocked (policy) (what)` of spec 014 FR5, logged when a check of this spec stops a load, a script, a style, an API call, a navigation, an embedding or a send, with the policy, the directive or rule, what it stopped and the cause.
- **Policy container**: HTML's container of a document's or worker's policies (CSP list, embedder policy, referrer policy, integrity policy and the rest), inherited as HTML says.
- **Partition key**: what a profile keys storage, cookies, cache and connections by (top-level site, frame site, ancestor bit, nonce), FR15.

## Requirements

### Transcription and effects

- **FR1 — Transcribed.** Every standard of the scope MUST be transcribed and run as spec 020 FR1 says: algorithms step by step, definitions given as sentences as readings read twice, no constant answers, every header parsed by its grammar (Structured Fields, RFC 9651, where a header uses them), and every integration point ("monkey patch") applied to the transcription of the standard it patches, at the step it names.
- **FR2 — Policy containers.** Every policy MUST live in HTML's policy container of its document or worker and be inherited, copied and cloned exactly as HTML says for `about:blank`, `srcdoc`, `data:` and `blob:` documents, workers and history entries.
- **FR3 — What is blocked is an effect.** Every check of this spec that stops something MUST log a blocked effect with its cause before the standard's next step, and every report a policy sends MUST be a request effect (spec 020 FR8) with its body.

### Content Security Policy and Trusted Types

- **FR4 — CSP.** These MUST be exact: parsing a serialized CSP and a CSP list from `Content-Security-Policy`, `Content-Security-Policy-Report-Only` and `<meta http-equiv>` (with what `meta` may not set); every directive of §6, with `default-src`'s fallback lists and the effective directive of each request destination; source lists with schemes, hosts with wildcards, ports, paths, `'self'`, `'none'`, `'unsafe-inline'`, `'unsafe-eval'`, `'wasm-unsafe-eval'`, `'trusted-types-eval'`, `'unsafe-hashes'`, `'strict-dynamic'`, `'report-sample'`, `'report-sha256'`, `'report-sha384'`, `'report-sha512'`, `'unsafe-allow-redirects'`, `'unsafe-webtransport-hashes'`, nonces and hashes (SHA-256, SHA-384, SHA-512 through spec 063); the seven kinds of check of §2.3 (pre-request, post-request, inline, initialization, pre-navigation, navigation response, and WebRTC pre-connect) as the directives of §6.1 to §6.4 and the script directive checks of §6.7.1 define them, with §6.8's effective directive and fallback lists; the integrations with Fetch (requests and responses), HTML (inline scripts and styles, event handler attributes, `javascript:` URLs, `<base>`, form submission, navigation, `frame-ancestors`, workers), WebRTC, ECMAScript (`eval` and `Function` through `HostEnsureCanCompileStrings`, spec 014) and WebAssembly (`compile` and `instantiate`, spec 016 FR6); violation reports, `SecurityPolicyViolationEvent` with its fields and sample, and the stripping of URLs for reports.
- **FR5 — Trusted Types.** These MUST be exact: `TrustedHTML`, `TrustedScript`, `TrustedScriptURL`, `TrustedHTMLParserOptions`, `TrustedTypePolicy` (with `createParserOptions`), `TrustedTypePolicyFactory` (`createPolicy` with the `trusted-types` directive's names and `'allow-duplicates'`, `isHTML`, `isScript`, `isScriptURL`, `emptyHTML`, `emptyScript`, `getAttributeType`, `getPropertyType`, `defaultPolicy`), the default policy, every algorithm of §3, every injection sink of HTML and DOM that Trusted Types names (with `require-trusted-types-for 'script'`), and the violations and reports they cause.

### Permissions, sandboxing and activation

- **FR6 — Permissions Policy.** These MUST be exact: the header and report-only header by their structured grammar, the `allow` attribute and the legacy `allowfullscreen` (`allowpaymentrequest` is gone from Permissions Policy and HTML), inherited and container policies, allowlists with `self`, `src`, `*` and origins, every algorithm of §9, the introspection API a profile exposes, and reports. The set of policy-controlled features with their default allowlists MUST be data: those the standards of this project register, plus what each profile's browser knows, checked by running it.
- **FR7 — Sandboxing.** The `sandbox` attribute's tokens (`allow-downloads`, `allow-forms`, `allow-modals`, `allow-orientation-lock`, `allow-pointer-lock`, `allow-popups`, `allow-popups-to-escape-sandbox`, `allow-presentation`, `allow-same-origin`, `allow-scripts`, `allow-storage-access-by-user-activation`, `allow-top-navigation`, `allow-top-navigation-by-user-activation`, `allow-top-navigation-to-custom-protocols`, and what a profile adds), the sandboxing flag sets they parse into, CSP's `sandbox` directive, and every place HTML checks a flag MUST be exact.
- **FR8 — User activation.** Sticky and transient activation, the activation-triggering input events, the transient activation duration (a profile parameter, measured), consumption by the APIs that consume it, and the history-action activation MUST follow HTML, so that every API that requires activation is gated exactly.

- **FR25 — The Permissions API.** `navigator.permissions.query` with every permission name a profile knows, `PermissionStatus` with its `state` and `change` event, and each permission's state as the profile's default or the user's choice (spec 014), MUST follow W3C Permissions, with the permission names of each standard of this project; requesting and revoking where a profile exposes them MUST be exact too.
- **FR26 — The Sanitizer API.** `Sanitizer` with its configuration, `setHTML` and `setHTMLUnsafe`, `Document.parseHTML` and `parseHTMLUnsafe`, the built-in safe default configuration, and their interaction with Trusted Types (FR5) MUST follow HTML §8.6, where the pinned HTML has the Sanitizer, and the Sanitizer API's pinned draft only for what HTML does not yet have, with the HTML parser of spec 020.

### Requests, responses and navigation

- **FR9 — Referrers.** Every referrer policy (`no-referrer`, `no-referrer-when-downgrade`, `same-origin`, `origin`, `strict-origin`, `origin-when-cross-origin`, `strict-origin-when-cross-origin`, `unsafe-url`, and the empty policy), each delivery (header, `meta`, the `referrerpolicy` attributes, CSS's), the default of each profile, and "determine request's referrer" with its stripping MUST be exact.
- **FR10 — Mixed content and upgrades.** Upgradeable and blockable content, "upgrade a mixed content request to a potentially trustworthy URL", "should fetching request be blocked as mixed content", "should response to request be blocked as mixed content", "does settings prohibit mixed security contexts", Upgrade Insecure Requests (directive, header, inheritance, navigation upgrades), Fetch's HTTPS upgrade steps and HSTS (`Strict-Transport-Security` parsing, the known-host cache as state, `includeSubDomains`, `max-age`, and each profile's preload list as data at that browser's version) MUST be exact.
- **FR11 — Integrity.** Integrity metadata parsing with its options, the strongest-hash rule, response verification for scripts, styles and preloads (and every destination a profile verifies), the `integrity` link processing option, `Integrity-Policy` and `Integrity-Policy-Report-Only`, and integrity violation reports MUST be exact.
- **FR12 — Response and request checks.** `Sec-Fetch-Dest`, `-Mode`, `-Site` and `-User` on every request, `Cross-Origin-Resource-Policy` (`same-site`, `same-origin`, `cross-origin`, and the embedder policy's effect on it), `nosniff` with the MIME type checks of scripts, styles and workers, Opaque Response Blocking with its sniffing (spec 020 FR18), the bad ports list, and Local Network Access (address spaces from the connection's address, a choice of spec 069 FR4; the preflight or permission each profile asks for; every integration of the draft) MUST be exact.
- **FR13 — Cross-origin isolation.** `Cross-Origin-Opener-Policy` and its report-only form (`unsafe-none`, `same-origin-allow-popups`, `same-origin`, `noopener-allow-popups`, and the browsing context group switches and reports they cause), `Cross-Origin-Embedder-Policy` (`unsafe-none`, `require-corp`, `credentialless`) and its report-only form, Document-Isolation-Policy, `crossOriginIsolated` and what it unlocks (`SharedArrayBuffer`, spec 024 FR3; precise timers), `Origin-Agent-Cluster`, credentialless iframes, and `X-Frame-Options` with its interaction with `frame-ancestors` MUST be exact, with secure contexts (W3C Secure Contexts: potentially trustworthy origins and URLs, `isSecureContext`) as they decide these and every API gated on them.
- **FR14 — Document Policy.** Parsing, required policies and their compatibility, the `policy` attribute, blocking of a response that does not meet its required policy, every configuration point that a profile knows, and reports MUST be exact.

### Partitioning, storage access and clearing

- **FR15 — Partitions.** Storage keys and storage buckets (the Storage standard), the partitioning of every storage of spec 024, of cookies (with `Partitioned`, spec 069 FR7), of the HTTP cache and connection pools (spec 069 FR1, FR2), of service workers, BroadcastChannel, shared workers, blob URLs and Web Locks MUST follow each profile's partition key, a profile parameter set to what that browser does, checked by running it. Whether a profile sends third-party cookies at all, and what its tracking protections block (classifier lists, heuristics), MUST be profile parameters; where a browser's classifier is closed, its verdict for a site MUST be a choice the harness can set.
- **FR16 — Storage Access API.** `document.hasStorageAccess`, `requestStorageAccess` (with its user activation, permission and prompt as choices), the per-frame and per-page grants, and their interaction with sandboxing (FR7) and partitioning (FR15) MUST be exact.
- **FR17 — Clear-Site-Data.** Parsing and every type (`cache`, `cookies`, `storage`, `executionContexts`, `clientHints`, `prefetchCache`, `prerenderCache`, `*`, and what a profile adds) MUST clear exactly the state each names, as effects.

### Reporting, hints, identity and privacy signals

- **FR18 — Reporting and NEL.** `Reporting-Endpoints` and the legacy `Report-To` where a profile has it, report generation, queuing and serialization (`application/reports+json`), delivery as request effects whose timing and batching are choices, `ReportingObserver` with its buffer, and Network Error Logging (the `NEL` header, the policy cache, sampling rates as random choices, every network error type, reports) MUST be exact.
- **FR19 — Client Hints.** The client hints set, the `Accept-CH` cache, `Critical-CH` with its retry, `Delegate-CH` and permissions policy delegation, the `ACCEPT_CH` frame, the low-entropy hints, every `Sec-CH-UA-*` field with each profile's values (brands and their GREASE order as that browser computes them, platform, versions, model, architecture, bitness, form factors, WoW64), `navigator.userAgentData` with `getHighEntropyValues`, the `User-Agent` string, and the other hints (device memory, viewport width, DPR, `Save-Data`, network information, user preference media features) MUST be exact, with each value a profile parameter or a choice of spec 014.
- **FR20 — Identity, credentials and signals.** FedCM (`IdentityCredential`, the IdP's well-known file, config, accounts, assertion and disconnect endpoints as request effects, the dialogs' outcomes as choices), Digital Credentials (the request and the wallet's answer as a choice), Device Bound Session Credentials (registration, refresh and the signatures through spec 063), Global Privacy Control, and each profile's bounce-tracking mitigations MUST follow their standards, with what the user does as choices (spec 014).
- **FR21 — One engine's features.** Fenced frames, Private State Tokens, Private Click Measurement, Attribution Reporting, signed exchanges, Web Bundles and connection allowlists MUST come only through version sets that name their drafts at pinned commits (spec 003 FR12), turned on by the profile of the browser that ships them, checked by running it.

### Order, checks and proofs

- **FR22 — Order of work.** *(review)* Phase 1 (spec 006 M21): FR1 to FR13 and FR15, the reports of CSP, COOP, COEP and integrity. The `blocked` effects of FR3, an effect kind that only properties read, and their causes come in spec 006 M5 (spec 014 FR20). Phase 2: FR14, FR16 to FR21. Until a check is on `main`, the environment MUST stop with `unsupported` and the standard's section at the step where it applies, never let the request or the script through silently. Its phases are checkpoints of completeness, not a schedule: once this subsystem has its agent, every phase is worked on in bulk, by construct, until the subsystem is complete, and spec 004 FR25 counts each (spec 002 FR18, spec 006 DEC-8, DEC-9).
- **FR23 — Conformance.** These WPT directories MUST run under spec 004 FR2 with expectations, under each browser profile: `content-security-policy`, `trusted-types`, `permissions-policy`, `html/browsers/sandboxing`, `html/user-activation`, `referrer-policy`, `mixed-content`, `upgrade-insecure-requests`, `https-upgrades`, `hsts`, `subresource-integrity`, `fetch/metadata`, `fetch/cross-origin-resource-policy`, `fetch/nosniff`, `fetch/orb`, `fetch/corb`, `fetch/security`, `fetch/local-network-access`, `html/cross-origin-opener-policy`, `html/cross-origin-embedder-policy`, `html/document-isolation-policy`, `html/anonymous-iframe`, `html/browsers/origin/origin-keyed-agent-clusters`, `secure-contexts`, `x-frame-options`, `document-policy`, `reporting`, `network-error-logging`, `deprecation-reporting`, `intervention-reporting`, `clear-site-data`, `client-hints`, `ua-client-hints`, `device-memory`, `netinfo`, `permissions`, `permissions-request`, `permissions-revoke`, `sanitizer-api`, `storage-access-api`, `gpc`, `nav-tracking-mitigations`, `fedcm`, `digital-credentials`, `device-bound-session-credentials`, and, under the version sets of FR21, `fenced-frame`, `trust-tokens`, `private-click-measurement`, `signed-exchange`, `web-bundle` and `connection-allowlist`. `cargo xtask differential <browser> --policies` MUST run generated pages with generated policies and compare the blocked effects, reports and console messages with each browser under its profile.
- **FR24 — Theorems.** These MUST be proved for every page, policy and profile:
  - `csp_more_policies_block_more`: enforcing one more policy never lets through anything that was blocked;
  - `csp_none_blocks_all`: every request whose effective directive (§6.8, with its fallback list) has the source list `'none'` is blocked;
  - `csp_nonce_only`: when the effective directive for inline scripts allows nonces alone, without `'strict-dynamic'`, `'unsafe-inline'` or hashes, an inline script runs only if its nonce matches;
  - `tt_required_means_no_string`: under `require-trusted-types-for 'script'`, no string reaches a script sink without passing a policy;
  - `pp_never_widens`: a frame cannot use a feature that the policy of its parent disables for its origin;
  - `sandbox_accumulates`: a nested browsing context's sandboxing flags include its parent's;
  - `default_referrer_no_downgrade`: under `strict-origin-when-cross-origin`, no request from an HTTPS page to a URL that is not potentially trustworthy (Referrer Policy §8.3; `http://localhost` is trustworthy) carries a referrer;
  - `sri_mismatch_blocks`: a response whose body does not match its integrity metadata is never used;
  - `blocked_is_logged`: every check that stops something logs one blocked effect for each policy it violates (CSP §4.1.2 reports each violated policy), and none when it violates none.

## The shape in Lean

```lean
namespace Web.Security

inductive SourceExpr where
  | scheme (s : String) | host (scheme : Option String) (host : HostPattern) (port : PortPattern) (path : Option String)
  | self | none | unsafeInline | unsafeEval | wasmUnsafeEval | trustedTypesEval | unsafeHashes | strictDynamic | reportSample
  | reportHash (alg : HashAlgorithm) | unsafeAllowRedirects | unsafeWebTransportHashes
  | nonce (n : String) | hash (alg : HashAlgorithm) (digest : ByteArray)

structure Directive where (name : String) (value : List String)
structure CspPolicy where (directives : List Directive) (disposition : Disposition) (source : PolicySource)
structure PolicyContainer where
  csp : List CspPolicy
  embedder : EmbedderPolicy
  referrer : ReferrerPolicy
  integrity : IntegrityPolicy
  -- … every policy HTML keeps there

/-- The answers of the checks of §6.1 to §6.4 and §6.7.1; a `blocked` answer logs a blocked effect (FR3). -/
inductive Verdict where | allowed | blocked (policy : String) (rule : String)

def cspPreRequest : PolicyContainer → Request → Verdict
def cspPostRequest : PolicyContainer → Request → Response → Verdict
def cspInline : PolicyContainer → Element → InlineType → String → Verdict
def cspStringCompilation : PolicyContainer → String → Verdict
def permissionsAllowed : PermissionsPolicy → Feature → Origin → Bool
def determineReferrer : Request → Option Url
def partitionKey : Profile → Environment → PartitionKey

theorem csp_more_policies_block_more (c : PolicyContainer) (p : CspPolicy) (r : Request) :
    cspPreRequest c r ≠ .allowed → cspPreRequest { c with csp := p :: c.csp } r ≠ .allowed
```

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO xtask gen --check` (each standard's round trip, readings listed) | integration |
| FR2 | `TODO policy_container_inheritance_cases` | unit |
| FR3 | `TODO theorem Web.Security.blocked_is_logged` | proof |
| FR4 | `TODO suite wpt/content-security-policy` | conformance |
| FR5 | `TODO suite wpt/trusted-types` | conformance |
| FR6 | `TODO suite wpt/permissions-policy` | conformance |
| FR7 | `TODO suite wpt/html/browsers/sandboxing` | conformance |
| FR8 | `TODO suite wpt/html/user-activation` | conformance |
| FR25 | `TODO suite wpt/permissions`, `TODO suite wpt/permissions-request`, `TODO suite wpt/permissions-revoke` | conformance |
| FR26 | `TODO suite wpt/sanitizer-api` | conformance |
| FR9 | `TODO suite wpt/referrer-policy` | conformance |
| FR10 | `TODO suite wpt/mixed-content`, `TODO suite wpt/upgrade-insecure-requests`, `TODO suite wpt/https-upgrades`, `TODO suite wpt/hsts` | conformance |
| FR11 | `TODO suite wpt/subresource-integrity` | conformance |
| FR12 | `TODO suite wpt/fetch/metadata`, `TODO suite wpt/fetch/cross-origin-resource-policy`, `TODO suite wpt/fetch/nosniff`, `TODO suite wpt/fetch/orb`, `TODO suite wpt/fetch/local-network-access` | conformance |
| FR13 | `TODO suite wpt/html/cross-origin-opener-policy`, `TODO suite wpt/html/cross-origin-embedder-policy`, `TODO suite wpt/html/document-isolation-policy`, `TODO suite wpt/html/browsers/origin/origin-keyed-agent-clusters`, `TODO suite wpt/secure-contexts`, `TODO suite wpt/x-frame-options` | conformance |
| FR14 | `TODO suite wpt/document-policy` | conformance |
| FR15 | `TODO partition_keys_per_profile` (generated pages in each browser) | differential |
| FR16 | `TODO suite wpt/storage-access-api` | conformance |
| FR17 | `TODO suite wpt/clear-site-data` | conformance |
| FR18 | `TODO suite wpt/reporting`, `TODO suite wpt/network-error-logging` | conformance |
| FR19 | `TODO suite wpt/client-hints`, `TODO suite wpt/ua-client-hints`, `TODO suite wpt/device-memory`, `TODO suite wpt/netinfo` | conformance |
| FR20 | `TODO suite wpt/fedcm`, `TODO suite wpt/digital-credentials`, `TODO suite wpt/device-bound-session-credentials`, `TODO suite wpt/gpc` | conformance |
| FR21 | `TODO suite wpt/fenced-frame` (under its version set) | conformance |
| FR22 | `review: phase 1's checks on main before phase 2's; no silent pass-through` | review |
| FR23 | `TODO xtask conformance wpt` (FR23's directories); `TODO xtask differential chromium --policies` | conformance, differential |
| FR24 | `TODO theorem Web.Security.csp_more_policies_block_more`, `TODO theorem Web.Security.csp_none_blocks_all`, `TODO theorem Web.Security.csp_nonce_only`, `TODO theorem Web.Security.tt_required_means_no_string`, `TODO theorem Web.Security.pp_never_widens`, `TODO theorem Web.Security.sandbox_accumulates`, `TODO theorem Web.Security.default_referrer_no_downgrade`, `TODO theorem Web.Security.sri_mismatch_blocks` | proof |

## Decision log

### DEC-1 — Policies in the stack

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". The security policies decide what a page may do, and their standards are algorithms, so they come in like the WHATWG standards. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Every policy WPT has, and each browser's own

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." This spec now takes every directory of WPT about policies, privacy and credentials that no other spec names (the tooling lane's count: 1,122 files in 32 directories, beside the 8 directories it already had), and the features that one engine ships come through version sets turned on by that engine's profile, so that a page that uses them is checked under the browser that has them. The Storage Access API and User-Agent Client Hints, which the tooling lane's map gave to spec 024, are here, with partitioning and the other client hints they belong with. Coordinator's decision, Dec 28 2026.

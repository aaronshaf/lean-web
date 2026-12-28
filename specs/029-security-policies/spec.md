**ID**: `029-security-policies` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: security · **Builds on**: spec 014, spec 020, spec 069

# Security and privacy policies

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The policies a browser applies to pages: Content Security Policy and Trusted Types, Permissions Policy and sandboxing, Referrer Policy, Mixed Content, Subresource Integrity, Fetch Metadata, the cross-origin policies and isolation, partitioned storage and cookies, and HSTS. They are written as algorithms in their standards, so they are transcribed like spec 020's, and what they block becomes an effect, so "this page's policy blocks every inline script" is a property that can be checked and proved. Origins, CORS and credentials are spec 020's phase 2.

## Terms

- **Blocked effect**: an effect (spec 014 FR5) logged when a policy stops something, with the policy, what it stopped and the cause.

## Requirements

- **FR1 — Content Security Policy and Trusted Types.** CSP Level 3, with its integration points in HTML, Fetch and WebAssembly (spec 016 FR6), and Trusted Types MUST be transcribed and enforced as their standards define, reports included (as request effects).
- **FR2 — Permissions and sandboxing.** Permissions Policy, iframe sandboxing, the `allow` attribute, and HTML's user activation rules MUST decide what a document may use.
- **FR3 — Requests and responses.** Referrer Policy, Mixed Content, Subresource Integrity, Fetch Metadata, Cross-Origin-Resource-Policy, Cross-Origin-Embedder-Policy and Cross-Origin-Opener-Policy, and cross-origin isolation (which spec 024 FR2 needs) MUST be exact.
- **FR4 — Partitions.** Storage and cookie partitioning as each profile partitions (the Storage standard, partitioned cookies), HSTS (RFC 6797) with each profile's preload list as data, and the rules each profile applies to requests to local networks, MUST be profile parameters applied exactly.
- **FR5 — What is blocked is an effect.** Every policy check that stops a load, a script, an API call or a navigation MUST log a blocked effect with its cause.
- **FR6 — Conformance.** WPT's `content-security-policy`, `trusted-types`, `permissions-policy`, `referrer-policy`, `mixed-content`, `subresource-integrity`, `fetch/metadata`, `html/cross-origin-opener-policy`, `html/cross-origin-embedder-policy` and `html/browsers/sandboxing` MUST run under spec 004 FR2.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO suite wpt/content-security-policy`, `TODO suite wpt/trusted-types` | conformance |
| FR2 | `TODO suite wpt/permissions-policy`, `TODO suite wpt/html/browsers/sandboxing` | conformance |
| FR3 | `TODO suite wpt/referrer-policy`, `TODO suite wpt/mixed-content`, `TODO suite wpt/subresource-integrity`, `TODO suite wpt/fetch/metadata` | conformance |
| FR4 | `TODO partitioning_per_profile_cases` | unit |
| FR5 | `TODO every_block_logs_an_effect` | unit |
| FR6 | `TODO xtask conformance wpt` (the directories of FR6) | conformance |

## Decision log

### DEC-1 — Policies in the stack

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". The security policies decide what a page may do, and their standards are algorithms, so they come in like the WHATWG standards. Coordinator's decision on the split, Dec 28 2026.

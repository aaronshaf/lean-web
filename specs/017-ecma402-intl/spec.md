**ID**: `017-ecma402-intl` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: intl · **Builds on**: spec 010, spec 012, spec 013, spec 061

# ECMA-402 (Intl)

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The internationalization API, which spec 013 FR7 left out until now: ECMA-402 transcribed and run like ECMA-262, with the data and algorithms it relies on: CLDR, Unicode's Locale Data Markup Language (UTS #35), collation and segmentation from spec 061, and the time zone database. Engines differ mostly in the versions of CLDR and ICU they ship, so the locale data is a parameter of each engine profile.

## Terms

- **CLDR**: the Unicode Common Locale Data Repository, at the versions the profiles pin (spec 003 FR7).
- **Implementation-dependent results**: where ECMA-402 lets an implementation choose: patterns, the best-fit matcher, the available locales, localized names.

## Requirements

- **FR1 — ECMA-402 as data.** The latest published edition of ECMA-402 MUST be transcribed into the notation, checked by a round trip against its published source, generated and run with ECMA-262 (spec 010 FR1–FR4).
- **FR2 — Locale data per profile.** CLDR's data MUST be read from its published files at the version each engine profile pins, with that profile's implementation-dependent results (the best-fit matcher, the default locale, the available locales) as profile parameters (spec 012 FR8); the test262 profile MUST use the latest CLDR.
- **FR3 — The algorithms exact.** Number, date and time (with the pinned time zone database), relative time, list, plural, display names, duration and segmentation formatting, and collation, MUST be computed exactly from the data by ECMA-402's steps and the algorithms of UTS #35 and spec 061 that they rely on; what ECMA-402 leaves to the implementation MUST be the profile's.
- **FR4 — Conformance.** test262's `intl402` MUST run under spec 004 FR1 with expectations, and `cargo xtask differential <engine> --intl` MUST compare formatted results with each engine under its profile.
- **FR5 — Until then.** *(review)* Until this spec's milestone (spec 006 M15), `intl402` MUST stay on the skip list with spec 013 FR7 as its reason.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO xtask gen --check` (round trip of ECMA-402) | integration |
| FR2 | `TODO cldr_versions_per_profile` | unit |
| FR3 | `TODO suite test262/intl402` | conformance |
| FR4 | `TODO xtask differential node --intl` | differential |
| FR5 | `review: intl402 on the skip list with its reason until M15` | review |

## Decision log

### DEC-1 — Intl comes into scope

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". Spec 001 FR10 had left ECMA-402 out; the whole stack includes it. It comes after ECMA-262 itself (spec 006 M15). Coordinator's decision on the order, Dec 28 2026.

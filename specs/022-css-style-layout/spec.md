**ID**: `022-css-style-layout` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: css, layout · **Builds on**: spec 012, spec 014, spec 020

# CSS, style, layout and rendering

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

What the user sees, as semantics: style sheets parsed and cascaded into computed values, boxes laid out into geometry, frames rendered into a display list, and pointer events aimed at what is under the pointer. With it, properties about the screen can be checked and proved: an update does not shift content above the fold, a click forces no synchronous layout, a dialog covers the page, a button is visible before the page answers to it, cumulative layout shift stays under a bound.

Until each phase of this spec is in, spec 020 FR12 keeps what depends on it a choice, and spec 020 FR8 keeps CSS loads over-approximated, so a proof is sound at every phase; each phase only makes answers more precise.

## Terms

- **CSS standards**: the CSS Working Group's specifications this spec names, each at its latest published version (spec 003 FR7): the latest W3C publication (Recommendation, Candidate Recommendation or Working Draft), or the Editor's Draft where nothing is published. Unicode data for line breaking comes from the pinned Unicode version.
- **Style**: the cascaded, specified, computed and used values of every property for every element and pseudo-element.
- **Box tree and fragments**: the boxes that `display` generates, and the fragments layout gives them, with geometry in CSS pixels.
- **Reading**: where a CSS standard describes a result instead of giving steps (CSS 2's block and inline layout), the algorithm slean-typescript writes for it, in the notation, citing the sentences it implements.
- **Display list**: the ordered drawing operations of one frame, after paint order, before rasterization (spec 023 FR6).
- **Pinned fonts**: font files listed in `external.toml`, including Ahem, which WPT uses so that layout tests do not depend on font details.

## Requirements

- **FR1 — Standards as data.** These standards MUST be transcribed into the notation (spec 010 FR1) in `spec-data/<standard>/<version>/` and checked by a round trip against their published source like the WHATWG standards (spec 020 FR1): CSS Syntax, CSSOM, CSSOM View, Selectors, Cascading and Inheritance, Values and Units, Custom Properties, Conditional Rules, Media Queries, Fonts, Display, Box Model, Box Sizing, Flexible Box Layout, Grid Layout, Box Alignment, Positioned Layout, Overflow, Text, Inline Layout, Tables, Transforms, Transitions, Animations, Web Animations, Writing Modes, Fragmentation, Layout Instability, Intersection Observer and Resize Observer. Where a standard describes a result instead of steps, its reading MUST be in the notation beside it, citing each sentence it implements, and MUST be listed in `docs/css-readings.md` with the differential tests that check it (FR8).
- **FR2 — Style.** Every element and pseudo-element MUST get its computed values by the cascade (origins, cascade layers, specificity, order of appearance, `!important`, scoping), inheritance, initial values, custom properties with `var()` substitution, `calc()` and the other math functions, `@media`, `@supports`, `@layer`, `@import`, `@font-face` and `@keyframes`, from the user agent style sheet of the profile (spec 012 FR8), the page's style sheets, `style` attributes and the CSSOM's changes. `getComputedStyle`, `CSSStyleDeclaration`, `CSSStyleSheet`, constructable style sheets and `adoptedStyleSheets` MUST answer from it, replacing spec 020 FR12's choices for style values. Selectors MUST be complete (spec 020 FR3 has only the phase-1 subset).
- **FR3 — Exact invalidation.** What makes style or layout out of date MUST be exactly what the standards say: DOM mutations, attribute and class changes, `style` changes, style sheet changes, media query changes, font loads, viewport changes and animations. The forced-layout effects of spec 020 FR15 then use this instead of spec 020's over-approximation, so a read that does not need layout is not counted.
- **FR4 — Layout.** Box generation (`display`, anonymous boxes, `display: contents`, list markers, pseudo-elements), the block, inline, flex, grid and table formatting contexts, positioning (static, relative, absolute, fixed, sticky), intrinsic and extrinsic sizing (`min-content`, `max-content`, `fit-content`, aspect ratio), margins and their collapsing, floats and clearance, overflow, scroll containers with scroll positions as state, transforms and writing modes MUST produce fragments with geometry. `getBoundingClientRect`, `getClientRects`, `offset*`, `client*`, `scroll*`, `elementFromPoint`, `elementsFromPoint`, `IntersectionObserver` and `ResizeObserver` MUST answer from it. The viewport size and the device pixel ratio MUST be parameters of the harness (spec 041 FR6), with defaults.
- **FR5 — Fonts and text.** Text MUST be measured with the pinned fonts: advance widths, kerning, ascent, descent and line gap read from the fonts' own tables; font matching by the Fonts standard; white space processing, line breaking by Unicode's line breaking algorithm (UAX #14) and text transforms by the Text standard. Scripts that need complex shaping MUST stop as `unsupported` with the script's name until a shaping model is specified (OQ2); a font a page loads that is not pinned MUST make the measurements that use it choices.
- **FR6 — Rendering.** HTML's "update the rendering" steps MUST run at each rendering opportunity (spec 020 FR5) in the standard's order: animation frame callbacks, resize and scroll events, media query changes, animations and transitions, intersection and resize observations, then paint: stacking contexts and paint order (CSS 2 Appendix E), clipping, opacity and transforms into a display list, which is the frame's observation (spec 001 FR3). A pointer event that names coordinates MUST be targeted by hit testing on the current layout (spec 020 FR7).
- **FR7 — Jank and visual stability.** The semantics MUST record, with their causes (spec 014 FR6): every forced layout (spec 020 FR15); every layout shift, scored as the Layout Instability standard scores it (impact fraction times distance fraction) and logged as a `layoutShift` effect (spec 014 FR5); the steps of every task and of the work between two rendering opportunities, so that the cost of a task is observable in steps (spec 011 FR5). The property library (spec 041) MUST offer, at least: no forced layout caused by an event; no layout shift caused by an event outside a given region; cumulative layout shift of a scenario under a bound; every task caused by an event under a number of steps.
- **FR8 — Reference and differential.** What the CSS standards leave to the user agent MUST be a parameter of the profile (spec 012 FR8): the user agent style sheet, the layout unit and its rounding (exact rationals, or Chromium's sixty-fourths of a pixel), scrollbar sizes, default fonts and font fallback, form control rendering. `cargo xtask differential chromium --layout` and `firefox --layout` MUST compare, for generated pages that use only pinned fonts, the computed style and the geometry of every element after each frame, with the browser's profile (spec 004 FR7).
- **FR9 — Conformance.** These WPT directories MUST run under spec 004 FR2: `css/css-syntax`, `css/selectors`, `css/css-cascade`, `css/cssom`, `css/cssom-view`, `css/css-values`, `css/css-variables`, `css/css-conditional`, `css/mediaqueries`, `css/css-fonts`, `css/css-display`, `css/css-box`, `css/css-sizing`, `css/css-flexbox`, `css/css-grid`, `css/css-align`, `css/css-position`, `css/css-overflow`, `css/css-text`, `css/css-inline`, `css/css-tables`, `css/css-transforms`, `css/css-transitions`, `css/css-animations`, `web-animations`, `css/css-writing-modes`, `css/CSS2`, `layout-instability`, `intersection-observer` and `resize-observer`. Reference tests MUST compare as OQ1 decides.
- **FR10 — Phases.** *(review)* This spec MUST be built in three phases, each a milestone of spec 006: style (FR1's syntax, selectors, cascade, values, CSSOM and media standards, FR2, FR3), layout (FR4, FR5, the layout standards of FR1), rendering (FR6, FR7). Until a phase is on `main`, what depends on it MUST stay a choice or an over-approximated effect (spec 020 FR8, FR12).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO xtask gen --check` (round trip of each CSS standard); `review: docs/css-readings.md lists every reading with its differential tests` | integration, review |
| FR2 | `suite wpt/css/css-cascade`, `suite wpt/css/selectors`, `suite wpt/css/cssom`, `suite wpt/css/css-variables`; `TODO computed_style_matches_chromium` | conformance, differential |
| FR3 | `TODO only_layout_reads_after_writes_force_layout`; `TODO invalidation_cases` (one per cause the standards name) | unit |
| FR4 | `suite wpt/css/css-flexbox`, `suite wpt/css/css-grid`, `suite wpt/css/css-position`, `suite wpt/css/CSS2`; `TODO xtask differential chromium --layout` | conformance, differential |
| FR5 | `suite wpt/css/css-text`, `suite wpt/css/css-fonts`; `TODO ahem_metrics_exact` | conformance, unit |
| FR6 | `TODO update_the_rendering_order`; `TODO hit_testing_matches_chromium`; `suite wpt/intersection-observer`, `suite wpt/resize-observer` | unit, differential, conformance |
| FR7 | `suite wpt/layout-instability`; `TODO theorem Visual.no_shift_above_fold` (a sample page and update); `TODO task_steps_are_observed` | conformance, proof, unit |
| FR8 | `TODO xtask differential chromium --layout`, `TODO xtask differential firefox --layout`; `TODO ua_choices_are_profile_parameters` | differential, unit |
| FR9 | `TODO xtask conformance wpt` over the directories of FR9 | conformance |
| FR10 | `review: each phase's milestone in spec 006 checked by its exit criteria` | review |

## Decision log

### DEC-1 — The whole browser

vjeux, Dec 28 2026, after spec 020 DEC-2 had left layout and painting out: "Okay please put the whole browser in the plan". Style, layout and rendering come in as this spec, in phases after the web platform's phase 2 (spec 006), with choices standing in for them until then (spec 020 DEC-6).

### DEC-2 — Exact geometry, engine rounding as a profile

Layout computes with exact rationals, as the numbers of spec 012 do. Engines round to their own layout units (Chromium uses sixty-fourths of a pixel), which changes where text wraps and what overlaps by a pixel; that rounding is a parameter of each browser's profile, so a comparison with Chromium uses Chromium's rounding and a proof can be stated for every profile. Coordinator's decision, Dec 28 2026.

### DEC-3 — Readings for what CSS describes

Much of CSS 2's layout is a description of the result, not an algorithm. Writing an algorithm for it is unavoidable; keeping each such reading in the notation beside the sentences it implements, listing them, and testing each against two browsers keeps them auditable, and a disagreement between browsers becomes a profile parameter or a spec issue (spec 010 FR7). Coordinator's decision, Dec 28 2026.

### DEC-4 — Style first, then layout, then rendering

`getComputedStyle`, selectors and exact invalidation are what application code and testing libraries use most, and layout needs computed values as its input; rendering and visual stability need layout. Each phase is useful alone. Coordinator's decision, Dec 28 2026.

## Open questions

- **OQ1 — Reference tests.** WPT's reftests compare pixels. Compare display lists after a normalization (exact, but stricter than pixels in places), or rasterize (spec 023 FR6) and compare pixels with the browser profile's anti-aliasing? To decide when the rendering phase starts.
- **OQ2 — Complex shaping.** Which shaping model for scripts that need it (Arabic, Indic, Southeast Asian): transcribe OpenType's shaping model from its specifications, or treat glyph runs as choices checked against a pinned shaping engine's output in differential tests?

# Plan: properties, harnesses and reports (spec 041)

Written by the check agent for milestone M1 (spec 006, "M1 assignment"): the surface in miniature. The surface lane rewrites this plan in M5.

## Tasks, in order

1. **The scenario as data** (FR6): the page's scripts, the server model (responses per URL), the user events with their counts, the property, the bounds. In M1 a scenario is written as JSON (`harness.json`, spec 040 FR9) and as a Lean term for theorems. Shown by `scenario_to_choices`.
2. **One property**: `never(request().causedBy(click(selector)))` (FR3), translated once to the shape of spec 051 FR8 and used by the checker and by the theorem (FR4).
3. **The report** (FR10): the property, the trace as its choices with the effects and their cause chains, the `*.choices` file that replays it, what was covered, and the exit codes of FR10. Shown by golden files for a pass, a violation and a search cut by a bound.

## Not in M1

The TypeScript API, tla-ts's conventions, default domains, built-in properties, source-mapped traces, configuration files (FR1–FR3 beyond the one property, FR8, FR11, FR12).

# Plan: the front end (spec 040)

Written by the check agent for milestone M1 (spec 006, "M1 assignment"): a stub that passes JavaScript through. The front-end lane rewrites this plan in M5.

## Tasks, in order

1. **The input directory** (FR9): `crates/front` takes a page or an entry file and its JavaScript files, and writes `manifest.json` (format version, version set, one SHA-256 per file), `graph.json` (modules with their specifiers, kinds and resolved dependencies), `types.json` (empty in M1), `harness.json` (the scenario, spec 041 FR6) and `modules/`. Shown by `front_end_input_roundtrip` (write, read back, compare; a changed byte is refused).
2. **Refusals**: a TypeScript file, an import, or a file outside the project is refused with a message that names the requirement that will cover it, never skipped (spec 002 FR13). Shown by `stub_refuses_what_it_does_not_do`.
3. **The loader** on the Lean side, `Run.Input.load`, in `lean/Run/Check/`: reads the directory and checks the hashes.

## Not in M1

Everything else: parsing TypeScript, type stripping, module resolution, types, source maps, bundlers (FR2–FR8, FR10, FR11).

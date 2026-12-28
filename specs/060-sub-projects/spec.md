**ID**: `060-sub-projects` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: spec 001, spec 003, spec 006

# Sub-projects

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The whole stack a browser runs, formalized in Lean so that browsers can be checked against it (spec 001 DEC-8), is too large to build as one undivided project. It is split into sub-projects. The parts that do not depend on JavaScript (Unicode, compression, cryptography, fonts, 2D rendering, images, shading languages and GPU pipelines, media codecs, network protocols, WebAssembly's core language) are standalone Lean libraries; the browser environment binds them to the JavaScript semantics. Each sub-project has its own specs, suites, expectations, lanes and landing checks, so it can be built, checked and used alone, by this project or by anyone, and moved to a repository of its own if vjeux decides so (DEC-2).

## Terms

- **Sub-project**: a set of Lean libraries in `lean/`, the specs that define them, their suites and expectations, and the lanes that own them.
- **Standalone**: a sub-project that imports no library of the JavaScript semantics (`Ecma`, `EcmaEngine`, `EcmaParse`, `Host`) and none of the environments (`Web`, `Node`).
- **Binding**: the part of an environment that exposes a standalone sub-project to JavaScript, for example `lean/Web/Graphics/` over `Raster` and `Images`.

## Requirements

- **FR1 — The sub-projects.** The repository MUST hold these sub-projects, each with its libraries, its specs and its lanes in spec 006:
  - JavaScript: `Ecma`, `EcmaEngine`, `EcmaParse`, `Host` (specs 010–015).
  - WebAssembly: `Wasm` (spec 016); standalone for the core language, bound by `Web` and `Node`.
  - Intl: `Intl` (spec 017).
  - Unicode: `Unicode` (spec 061); standalone.
  - Compression: `Compression` (spec 062); standalone.
  - Cryptography: `Crypto` (spec 063); standalone.
  - Fonts: `Fonts` (spec 064); standalone.
  - 2D rendering: `Raster` (spec 065); standalone.
  - Images: `Images` (spec 066); standalone.
  - Shading languages and GPU pipelines: `Shaders` (spec 067); standalone.
  - Media codecs: `Codecs` (spec 068); standalone.
  - Network protocols: `Net` (spec 069); standalone.
  - The browser environment: `Web` (specs 020, 022–024, 026, 027, 029).
  - Node: `Node` (spec 021).
  - Checking and proving: `Check`, `Logic`, `Effects`, `Models`, `React` and the layers (specs 030–033, 040, 041, 050–053).
- **FR2 — Standalone means no JavaScript.** A standalone sub-project MUST import only Lean's own library (spec 003 FR4), the standalone sub-projects listed for it in spec 003 FR2, and the notation's Lean types (spec 010 FR1), which move from `Ecma` to a library of their own, `Notation`, when the first standalone sub-project transcribes a standard. `cargo xtask deps` MUST refuse any other import.
- **FR3 — Each sub-project checks alone.** Each sub-project MUST have its own entries in the landing map (spec 004 FR10), its own suites and expectations files (`tests/expectations/<suite>/`), and `cargo xtask full-check --cycle --sub-project <name>` MUST run its whole cycle alone. A landing MUST run the checks of the sub-projects its files touch and of those that import them, and no others.
- **FR4 — Movable.** *(review)* A standalone sub-project MUST be kept movable: its libraries, specs, suites and expectations MUST NOT depend on a file outside it other than the shared tools (`xtask`, `crates/notation`, `crates/versions`), so that it can become a repository of its own when vjeux decides. How this repository would then use it is decided then: today spec 003 FR4 allows no Lake package.
- **FR5 — One cap, one queue.** *(review)* All sub-projects together MUST stay within spec 006 FR4's cap of agents and land through the coordinator (spec 006 FR10). A sub-project is not a project of its own for the cap unless vjeux says so.
- **FR6 — One profile through every sub-project.** Where a sub-project models what a standard leaves to the implementation, it MUST take the engine or browser profile (spec 012 FR8, spec 001 FR13) as a parameter, so that an environment passes one profile through every sub-project it binds.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO sub_projects_are_listed` (each library of the list in the lakefile once it exists, each lane in spec 006); `review: the list against the repository, each milestone` | unit, review |
| FR2 | `TODO xtask deps` (no standalone sub-project imports a library of JavaScript or of an environment) | integration |
| FR3 | `TODO landing_map_covers_each_sub_project`; `TODO xtask full-check --cycle --sub-project` | unit, integration |
| FR4 | `review: a standalone sub-project builds with only its own directories and the shared tools` | review |
| FR5 | `review` | review |
| FR6 | `TODO profile_reaches_every_binding` | unit |

## Decision log

### DEC-1 — Sub-projects in one repository

vjeux, Dec 28 2026, 11:48 Paris, on the plan for the whole stack: "You may want to split into sub projects". The split follows the standards: everything that does not need JavaScript becomes a standalone library, so that a TrueType rasterizer, a PNG decoder or the semantics of GLSL can be built, checked and used alone. They stay in this repository: the notation's tools, the landing checks and the version sets are shared, a change across sub-projects lands as one commit, and the GitHub access granted to the coordinator covers this repository only. Coordinator's decision, Dec 28 2026.

### DEC-2 — A repository of its own is vjeux's call

Moving a sub-project to a repository of its own needs his decision and access. FR2 and FR4 keep that possible at any time.

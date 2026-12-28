**ID**: `032-engine-data-structures` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: fast · **Builds on**: spec 011, spec 012, spec 030, spec 031

# Engine data structures (L3)

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The spec's data model is built for clarity: objects as maps from keys to property descriptors, environments as records of named bindings, Numbers as exact binary64, Strings as flat lists of code units. L3 is a second concrete model (spec 011) that uses what JavaScript engines use instead, and proves that it represents the spec's state: hidden classes with slot arrays, dense element arrays, small integers next to doubles, ropes and interned strings, frames with slots. Because the machine and L1/L2 are proved against the model's laws, they run on L3 unchanged.

## Terms

- **Shape** (hidden class): a description of an object's own property keys, their order, attributes and slot indices, shared by objects with the same layout; shapes form a transition tree.
- **Abstraction function**: `abs : Fast.State → EcmaEngine.State`, mapping L3's representation to the exact model's.
- **Refinement**: every L3 operation, mapped by `abs`, equals the exact model's operation on the mapped state.

## Requirements

- **FR1 — L3 is a model.** `Fast` MUST be an instance of `Ecma.Model` (spec 011 FR1) and MUST prove its laws: `theorem Fast.laws : Ecma.Laws Fast.ops`.
- **FR2 — Refinement theorem.** `theorem Fast.refines` MUST state that for every operation of the model, `abs (fastOp s args) = exactOp (abs s) (abs args)`, and its corollary that a run of the machine (or of L1+L2) on L3 has the same observation as on the exact model, for every program and choice stream.
- **FR3 — Objects.** Ordinary objects MUST be represented with shapes and slot arrays, with dictionary mode for objects whose shapes would grow without bound, and with integer-indexed elements in packed, holey or dictionary form; exotic objects (arrays, typed arrays, arguments, proxies, module namespaces, string objects, bound functions) keep their spec behavior through the same representation. Property enumeration order MUST stay the spec's (`OrdinaryOwnPropertyKeys`).
- **FR4 — Numbers.** Numbers MUST be represented as small integers when integral and in a fixed range, and as binary64 otherwise, with `-0` never a small integer; operations on small integers MUST fall back to binary64 exactly where the exact model's result leaves the range.
- **FR5 — Strings.** Strings MUST be represented as one-byte or two-byte flat arrays, ropes for concatenation, and interned for property keys; `abs` maps all of them to the code unit sequence.
- **FR6 — Environments.** Declarative environments for slot-resolved scopes (spec 031 FR3) MUST be frames with slots; captured variables live in frames shared by the closures that capture them.
- **FR7 — Garbage and canonical form.** L3 MUST provide reachability from the roots (the realm, the execution contexts, the job and task queues, pending timers and requests) and a canonical form of a state (unreachable objects removed, object identities renumbered in a fixed traversal order) for the checker (spec 050 FR5), with `theorem Fast.canonical_observation` stating that the canonical form has the same future observations, given the same choices with identities renamed.
- **FR8 — Hardware where checked.** Binary64 operations MAY use hardware in compiled code under spec 012 FR3; nothing else in L3 MAY use `implemented_by`.
- **FR9 — Same results on every suite.** Every conformance suite MUST give the same result per test on the fastest stack with L3 as on L0 (spec 004 FR8).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO theorem Fast.laws` | proof |
| FR2 | `TODO theorem Fast.refines` | proof |
| FR3 | `suite test262/built-ins/Object`, `suite test262/built-ins/Array`; `TODO shape_transition_cases` | conformance, unit |
| FR4 | `suite test262/built-ins/Number`; `TODO smi_overflow_cases` | conformance, unit |
| FR5 | `suite test262/built-ins/String`; `TODO rope_flatten_cases` | conformance, unit |
| FR6 | `suite test262/language/statements` | conformance |
| FR7 | `TODO theorem Fast.canonical_observation` | proof |
| FR8 | `TODO xtask overrides --check` | integration |
| FR9 | `TODO xtask conformance --layers fastest --compare L0` | conformance |

## Decision log

### DEC-1 — A second model, not a rewrite of the machine *(proposed)*

Engine data structures enter as a model that meets the same laws, so the machine, L1 and L2 and every proof about them stay as they are; only `Fast.refines` is new. Proposed Dec 28 2026.

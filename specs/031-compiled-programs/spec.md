**ID**: `031-compiled-programs` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: compiled · **Builds on**: spec 015, spec 030

# Compiled programs (L2)

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Even with L1, the program itself is still interpreted: every call evaluates its Parse Nodes through the syntax-directed operations again. L2 compiles each function, script and module once, when it is loaded, into a tree of Lean closures that does the same work without walking syntax, with names resolved to slots where the spec allows it. One theorem, proved by induction over syntax, covers every program, so nothing per program is trusted (spec 001 FR9).

## Terms

- **Closure tree**: the result of compiling a Parse Node: a Lean value of type `Code` whose run performs the node's evaluation.
- **Static facts**: what can be computed from syntax alone: bound names, var and lexical declarations, function and class shapes, label sets, early-error-free status, whether a scope contains direct `eval` or `with`.
- **Slot resolution**: replacing a name lookup through environment records by an index into a frame, when static facts show the lookup always reaches that binding.

## The shape in Lean

```lean
namespace Closure

def compile (n : ParseNode) (scope : StaticScope) : Code
theorem sound (n : ParseNode) (scope) (ctx : RunCtx) :
    (compile n scope).run ctx = Compiled.evaluate n ctx      -- for every node and context
```

## Requirements

- **FR1 — Compile once per load.** A function's body MUST be compiled once, when its function object's `[[ECMAScriptCode]]` is created or first called, and the closure tree MUST be shared by every call and every function object created from the same Parse Node.
- **FR2 — Static semantics at compile time.** Syntax-directed operations whose results depend only on syntax (`BoundNames`, `VarDeclaredNames`, `LexicallyScopedDeclarations`, `ContainsExpression`, `IsSimpleParameterList`, `ContainsUseStrict`, label sets, …) MUST be evaluated during compilation, not at each call.
- **FR3 — Slots only where sound.** Name lookups MAY be compiled to slot accesses only in scopes where static facts show no direct `eval`, no `with`, no sloppy-mode `arguments` aliasing that would observe the difference, and no other way to add or remove bindings; other scopes MUST compile lookups to the spec's environment record operations. Both are compilation strategies proved by FR4; neither is a fallback.
- **FR4 — One soundness theorem.** `theorem Closure.sound` MUST state that running a compiled node gives the same result, configuration, effects and choices as L1's evaluation of that node, for every node, scope and context, and MUST be proved by induction on the syntax.
- **FR5 — Generators, async and modules.** Compiled code MUST support suspension at `yield` and `await` with the same resumable states as L1 (spec 030 FR2), and module linking and evaluation (including cycles and top-level await) through the same theorem.
- **FR6 — Same results on every suite.** Every conformance suite MUST give the same result per test on L1+L2 as on L0 (spec 004 FR8).
- **FR7 — Source positions survive.** Compiled code MUST keep each node's source range for traces, errors and step coverage (spec 015 FR8, spec 010 FR8).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `TODO compile_once_per_node` | unit |
| FR2 | `TODO static_semantics_not_at_runtime` (instrumented run: no static semantics operation executed after load) | unit |
| FR3 | `TODO slot_resolution_cases` (eval, with, arguments aliasing) | unit |
| FR4 | `TODO theorem Closure.sound` | proof |
| FR5 | `suite test262/language/expressions/yield`, `suite test262/language/expressions/await`, `suite test262/language/module-code` | conformance |
| FR6 | `TODO xtask conformance --layers L1+L2 --compare L0` | conformance |
| FR7 | `TODO traces_keep_positions` | unit |

## Decision log

### DEC-1 — Closures, not code generation per program

Compiling each user program to Lean source (as tla-ts translates TypeScript to TLA+) would make every program's translation something to trust or prove separately. Closure compilation is a function from syntax to values inside Lean, so one theorem covers all programs, and there is no per-program build step. Accepted by vjeux, Dec 28 2026.

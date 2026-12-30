# Where `await` and `async` are reserved, and which targets are an early error

**Clause**: ES2026 §12.7.2 Keywords and Reserved Words, and §B.3.6 Runtime Errors for Function Call Assignment Targets.

**What the text says.** Of reserved words:

> `await` is reserved only inside async functions and modules. `async` is not reserved; it can be used as a variable name or statement label without restriction.

And of a call as a target, where the host is a web browser:

> When a function call (§13.3.6) is used as an assignment target in non-strict code, instead of producing an early error, a *ReferenceError* exception is thrown during evaluation of the assignment.

**The problem.** The grammars and the early error rules say something else in a few cases.

- `await` is reserved in a static block of a class, too, whatever is around it: a |ClassStaticBlockStatementList| is a |StatementList| with `Await` (§15.7), and the last of its early error rules is about a use of `await` in it (§15.7.1).
- A variable called `async` can't be the target in the head of a `for`-`of` loop: `for (async of xs)` could be the start of an arrow function, so the grammar has `[lookahead ∉ { let, async of }]` there (§14.7.5). `for ((async) of xs)` is allowed, and so is `for (async in x)`.
- A call is an early error in four kinds of targets, in non-strict code as well: `f() &&= 1`, `f() ||= 1` and `f() ??= 1` (§13.15.1), and inside of a pattern, `[f()] = xs` (§13.15.5.1). There the rule asks whether the AssignmentTargetType is not ~simple~, and that of a call is ~web-compat~. The note under the sentence says it of the first three.

**A program.**

```js
const parses = (text) => { try { Function(text); return true; } catch { return false; } };
print(parses("class A { static { await; } }"), parses("var await; await: ;"));
print(parses("for (async of []);"), parses("for ((async) of []);"), parses("for (async in {});"), parses("var async; async: ;"));
print(parses("f() = 1"), parses("f() += 1"), parses("f()++"), parses("for (f() of []);"));
print(parses("f() &&= 1"), parses("f() ||= 1"), parses("f() ??= 1"), parses("[f()] = []"), parses("({ a: f() } = {})"));
```

**What the transcription does.** It has the grammars and the rules as they are, and a run does what they say. The marks of the two sentences name this page.

**What engines do.** All three print `false true`, `false true true true`, `true true true true` and `false false false false false`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run (`tests/profiles/names-and-targets.js`).

**Known elsewhere.** The draft of Dec 23 2026 has both sentences as they were. We searched the web by keyword on Dec 30 2026 and found nothing about them.

# The name in the text of a bound function

**Clause**: ES2026 §10.4.1.3 BoundFunctionCreate, step 2, with §10.2.9 SetFunctionName and §20.2.3.5 Function.prototype.toString.

**What the text says.** The text of a bound function is “an implementation-defined String source code representation”, which has the syntax of a |NativeFunction|. Its name can be any |PropertyName|, for a bound function has no [[InitialName]] that would say which.

**The problem.** JavaScriptCore writes the *"name"* that the target had when it was bound, whatever it is, so that the text has not that syntax for every name.

**A program.**

```js
const f = function () {};
Object.defineProperty(f, "name", { value: "a b" });
f.bind().toString();
```

**What engines do.** JavaScriptCore writes `function a b() {`, and `function bound f() {` for a function that is bound twice. V8 writes `function () {`, and SpiderMonkey `function() {`. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

JavaScriptCore does something else, too, which is not here: when it has not made the *"name"* property of a function yet that comes from a computed key, that name counts as empty, in the text and in the *"name"* of the bound function ([the program](../../tests/profiles/name-that-nobody-asked-for.js)).

**What the transcription does.** The text. With the profile `javascriptcore` a bound function has a slot [[InitialName]] (`corrections.txt`, `name-of-a-bound-function`), and SetFunctionName puts the name there that `bind` hands it. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** This is no mistake of the text.

# Deferred imports in JavaScriptCore

**Clause**: Deferred Imports Evaluation of Dec 7 2026, `sec-getmodulenamespace`, step 3.c.i, `sec-ContinueDynamicImport`, step 6.d.i, and `sec-GatherAsynchronousTransitiveDependencies`, step 6.

**What the text says.** The names of a deferred namespace are those that the module exports, without *"then"*. And `import.defer()` never looks at the error of a module without `await` in it: the promise is fulfilled with the namespace, and whoever reads something of that gets the error.

A module with `await` in it is evaluated right away, also when it is one that the module imports, and the promise waits for it: when it has thrown before, the promise is rejected.

**The problem.** JavaScriptCore, which alone has the proposal, does three things otherwise.

**A program.** In `m.js` stands `export const then = 1, x = 2;`, and in `e.js` `throw new RangeError();`. In `a.js` stands `await 1; throw new URIError();`, and in `i.js` `import "./a.js";`.

```js
Object.getOwnPropertyNames(await import.defer("./m.js"));
const e = await import.defer("./e.js");
try { e.x; } catch {}
await import.defer("./e.js").catch((error) => error);
try { await import("./a.js"); } catch {}
await import.defer("./i.js");
```

**What engines do.** JavaScriptCore's list has *"then"* as well, although reading it gives *undefined* and it is no own property for `Object.hasOwn`. The second `import.defer("./e.js")` is rejected with the RangeError there; before the module has run, and for a module that only imports it, the promise is fulfilled. The last line is fulfilled there, too, and by the text it is rejected with the URIError; without the line in front of it both are, and stay so when they are asked again. JavaScriptCore 331672 was run on Dec 31 2026.

**What the transcription does.** With the profile `javascriptcore` all three are as there (`corrections.txt` of `defer-import-eval`, `deferred-imports-in-javascriptcore`), and `test262` follows the text; [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The bugs of WebKit were not searched for this.

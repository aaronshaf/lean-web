# Who called a function, and with what

**Clause**: Legacy reflection features for functions of Feb 28 2020, “get Function.prototype.caller”, steps 6 to 15, beside ES2026 §17.1 Forbidden Extensions.

**What the text says.** The *"caller"* of a function is the function whose execution context is right below its own. It is *null* when there is none, or when that one is a built-in function, `eval`, a strict function, a generator, an async function or a function of another realm. ES2026 has no such property, and says of one that an implementation adds:

> If an implementation extends any function object with an own property named *"caller"* the value of that property, as observed using [[Get]] or [[GetOwnProperty]], must not be a strict function object.

**The problem.** All engines look past some of what can stand between the two, and don't ask for the realm. 36 tests of test262 ask for the two properties: 23 that name them as a feature, and 13 in the folder `staging`; one of these, `function-caller-skips-eval-frames.js`, wants to see who called `eval`.

**A program.**

```js
function asked() { return [asked.caller === caller, asked.arguments.length]; }
function caller() { return asked(1, 2); }
caller();
```

**What engines do.** `asked.caller` is the function that called the latest call of `asked`, and `asked.arguments` an object with the arguments of that call, a new one each time. Both are *null* while `asked` is not being called. The caller is also *null* where a script, a module or strict code called it. For anything else in between the engines differ:

| Between the two | V8 | SpiderMonkey | JavaScriptCore |
|---|---|---|---|
| `call`, `apply`, `bind`, a Proxy, `Reflect.apply`, `Reflect.construct`, getters, conversions | who called that | who called that | who called that |
| other built-in functions | who called that for those that are in C++, else *null* | who called that | *null*, but for a few |
| `eval` | who called that | who called that | *null* |
| a generator or an async function | that function | *null* | *null* |
| the initializer of a field | *null* | *null* | who runs it: the constructor of a class that has none of its own, for one |
| a strict function that calls as its last step | *null* | *null* | who called that function: it has proper tail calls |

Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run, with every function that can be reached from the global object, and values whose methods ask who called them.

**What the transcription does.** It has the steps, which `EcmaEngine.CallerTest.callers_by_the_text` runs. With the profiles of the engines and `test262` the getter searches further (`corrections.txt` of `legacy-function-reflection`, `caller-of-a-function`), and `EcmaEngine.Callers` says what each engine makes of a function in between. [DIFFERENCES.md](../../DIFFERENCES.md) lists it. Where the two properties are is in [caller-on-the-prototype](caller-on-the-prototype.md) and [own-caller-of-a-function](own-caller-of-a-function.md).

**What is left.** In all three engines the arguments show the value that a parameter has *now*, if the engine keeps the parameter in the frame of the call. That is so when no closure, no `arguments` and no `eval` of the function can reach it, and the engines do not agree on all of these. In SpiderMonkey the array of a rest parameter stands in the place of the first argument that it has. Here they are those of the call ([the program](../../tests/profiles/assigned-parameter-in-arguments.js)). JavaScriptCore differs from here in four things ([the program](../../tests/profiles/caller-in-javascriptcore.js)):

- The descriptor of *"callee"* in `f.arguments` says that it can be enumerated, and `Object.entries` has it; `Object.keys` of the same object leaves it out. A function with a parameter that has a default does not do so. Here it can never be enumerated.
- `Reflect.construct.call(null, f, [])` ends its search, and so does a getter of the list in `Reflect.apply(Function.prototype.apply, f, [null, list])`; the direct calls do not. Here neither does.
- `Function.prototype[Symbol.hasInstance]` ends the search when a program calls it, and not when `instanceof` does. Here it never does.
- `await` of a promise whose *"constructor"* is a getter gives who called the async function, and here *null*.

**Known elsewhere.** Not looked for yet.

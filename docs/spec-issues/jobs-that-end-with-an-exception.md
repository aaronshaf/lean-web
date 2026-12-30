# A job that ends with an exception

**Clause**: ES2026 §9.5 Jobs and Host Operations to Enqueue Jobs, and §27.2.2.1 NewPromiseReactionJob.

**What the text says.** Of every job:

> The Abstract Closure must return a normal completion, implementing its own handling of errors.

**The problem.** The job of a promise reaction ends with "Return ? Call(_promiseCapability_.[[Resolve]], *undefined*, « _handlerResult_.[[Value]] »)", and the same with [[Reject]]. Those are the functions that a program's own constructor got through `Symbol.species`, and they can throw. Then the job returns a throw completion.

**A program.**

```js
class Mine { constructor(f) { f((v) => { print("resolve " + v); throw "from resolve"; }, (e) => { print("reject " + e); }); } }
const p = Promise.resolve(1);
p.constructor = { [Symbol.species]: Mine };
p.then((x) => x + 1);
```

**What the transcription does.** What the steps say: `resolve 2` is printed and the job ends with the exception, which the test host reports as one that nothing caught.

**What engines do.** SpiderMonkey 162.0.2 and JavaScriptCore 331672 do the same and report the exception. Node 26.15.1 calls the reject function with it, and prints `reject from resolve`: there the job does handle its own errors, by a step that the text does not have.

**Known elsewhere.** Not looked for yet.

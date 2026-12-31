# What test262 asks of `caller` and `arguments`

**Clause**: ES2026 §10.2.5 MakeConstructor ( _F_ [ , _writablePrototype_ [ , _prototype_ ] ] ), step 3, and §9.3.2 CreateIntrinsics, step 3, beside Legacy reflection features for functions of Feb 28 2020.

**What the text says.** By ES2026 `Function.prototype` has *"caller"* and *"arguments"* that throw, and §17.1 lets an implementation add own ones to a function that is not strict. The proposal has them on `Function.prototype`, where they answer, and forbids own ones.

**The problem.** test262 asks for both. `built-ins/ThrowTypeError/unique-per-realm-function-proto.js` wants the functions of `Function.prototype` to be %ThrowTypeError%, and 36 tests want `f.caller` and `f.arguments` to answer, such as `built-ins/Function/15.3.5.4_2-75gs.js`. Every engine fails the first one ([caller-on-the-prototype](caller-on-the-prototype.md)).

**A program.**

```js
function f() { return f.caller; }
Object.hasOwn(f, "caller");
```

**What the transcription does.** With the profile `test262` each function that is not strict and that can be a constructor has the two properties itself, in front of *"prototype"* (`corrections.txt` of `legacy-function-reflection`, `own-caller-of-a-function`), and CreateIntrinsics adds those of ES2026 to `Function.prototype`: both kinds of tests pass, and it is the way that §17.1 speaks of. What they answer is what SpiderMonkey answers, whose tests are those in `staging`. The functions are the same ones for all functions of a realm, and have no name. The other profiles have no such property; [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** None has properties of its own: `false` in Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672.

**Known elsewhere.** The issues of tc39/test262 were not searched for this.

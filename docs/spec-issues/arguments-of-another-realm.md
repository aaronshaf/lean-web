# The arguments of a function of another realm

**Clause**: Legacy reflection features for functions of Feb 28 2020, “get Function.prototype.arguments”, step 10.

**What the text says.** CreateUnmappedArgumentsObject makes the object, with the intrinsic objects of the realm that runs: the one of the getter.

**The problem.** The getter throws for a function of another realm by the text, and none of the engines does ([caller-on-the-prototype](caller-on-the-prototype.md)). So they have to say whose object it is.

**A program**, where `g` is `function g() { return get.call(g); }` of another realm and `get` the getter of this one:

```js
Object.getPrototypeOf(g()) === Object.prototype;
```

**What engines do.** *true* in V8 and SpiderMonkey. *false* in JavaScriptCore: there the object, its *"callee"* and its iterator are of the realm of the function. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** The step. The profile `javascriptcore` makes the object with the other realm's intrinsic objects (`corrections.txt` of `legacy-function-reflection`, `arguments-of-another-realm`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not looked for yet.

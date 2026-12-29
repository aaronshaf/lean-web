# The table of internal methods takes any object as newTarget

**Clause**: ES2026 §6.1.7.2 Object Internal Methods and Internal Slots, Table 5 (Additional Essential Internal Methods of Function Objects), the row [[Construct]].

**What the text says.** The table gives the internal method this signature:

> (a List of *any*, Object) → Object

**The problem.** The second argument is what a constructor sees as `new.target`. The four definitions of [[Construct]] (§10.2.2, §10.3.2, §10.4.1.2 and §10.5.13) take “a constructor” there, which is less than any Object. A host may have objects with a [[Construct]] of their own, and the two sentences ask for two different things of it.

Nothing in the text gives a [[Construct]] an object that is no constructor. Construct (§7.3.14) takes “a constructor” and passes it on, and `Reflect.construct` (§28.1.2) throws a *TypeError* for any other object first.

**A program.**

```js
function A() { print(new.target === A, typeof new.target); }
Reflect.construct(A, [], function () {});
new (new Proxy(A, {}))();
new (A.bind(null))();
for (const target of [{}, () => {}, Math.max]) {
  try { Reflect.construct(A, [], target); } catch (e) { print(e.name); }
}
```

**What the transcription does.** The transcription has the table and the four definitions as they are. `cargo xtask gen` refuses an internal method that takes less than its table says (spec 010 FR13), and has this row as the one exception (`is_narrower_in_the_text` in `crates/notation/src/members.rs`). What runs is the four definitions, so nothing is generated differently.

**What engines do.** All three print `false function`, `false function`, `true function`, and then `TypeError` three times: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run. So do our three profiles.

**Known elsewhere.** The draft on the web, as we read it on Dec 29 2026, has a sentence there instead of the signature: the internal method “takes arguments _argList_ (a List of ECMAScript language values) and _newTarget_ (a constructor)”. We searched for the pull request that changed it and did not find it.

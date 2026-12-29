# Descriptions in tables that the steps don't keep

**Clause**: ES2026, the descriptions in eighteen tables, by row below.

**What the text says.** These columns say in words what a field, an internal slot, an attribute or a method is for. For the rows here the steps, or another place of the text, say something else, or the words leave out a case.

| Row | What the table says | What the steps do |
|---|---|---|
| Table 40, [[EvaluationError]] (§16.2.1.6) | “*undefined* if no exception occurred or if [[Status]] is not ~evaluated~” | It is ~empty~ then, as the column beside it says, and ParseModule (§16.2.1.7.1) starts with that. No step sets *undefined*. |
| Table 40, [[CycleRoot]] | “Once Evaluate has completed, a module's [[DFSAncestorIndex]] is the depth-first traversal index of its [[CycleRoot]]” | Not in every cycle. Let _A_ import _B_, _B_ import _C_ and then _A_, and _C_ import _B_. InnerModuleEvaluation (§16.2.1.6.1.3.1) is through with _C_ before _B_ gets to _A_, so _C_ keeps the index of _B_, 1. Its [[CycleRoot]] is _A_, with 0. |
| Table 40, [[Status]] | “Transitions to ~unlinked~, ~linking~, ~linked~, … (in that order)” | It also goes back from ~linking~ to ~unlinked~ when a module of the cycle has an error (Link, §16.2.1.6.1.2). |
| Table 42, [[Visited]] (§16.2.1.6) | “the Cyclic Module Records that have been already loaded by the current loading process” | InnerModuleLoading (§16.2.1.6.1.1.1) puts a module there before it asks for what the module imports, and no module there that was loaded before. |
| Tables 89 and 90, [[NoTear]] (§29.1) | “Whether this event is allowed to read from multiple write events with equal memory range as this event”, and “to be read from multiple read events” | The other way round: when the field is *true*, such a read must not (Tear Free Reads, §29.7.3). |
| Table 63, [[IgnoreCase]], [[Multiline]], [[DotAll]] (§22.2.2.1.1) | “indicates whether *"i"* appears in the RegExp's flags” | UpdateModifiers (§22.2.2.7.4) makes such Records for a group: in `/(?i:a)/` the field is *true* for the group, and there are no flags. |
| Table 65, [[IteratingRegExp]], [[Global]], [[Unicode]] (§22.2.9.3) | “IsRegExp([[IteratingRegExp]]) is initially *true*”, and whether it “is global” or “in Unicode mode” | `RegExp.prototype[%Symbol.matchAll%]` (§22.2.6.9) makes the object with SpeciesConstructor and asks nothing of it. The other two come from the flags of the *this* value. |
| Table 13, [[Iterator]] and [[NextMethod]] (§7.4.1) | “An object that conforms to the iterator interface or the async iterator interface”, and its `next` method | GetIteratorDirect (§7.4.2) takes any object. `Iterator.prototype.drop` (§27.1.3.3.2) and nine others make a Record with *undefined* for the method first, to close an iterator with it. |
| Table 13, [[Done]] | “Whether the iterator has completed or been closed” | IteratorClose (§7.4.11) doesn't set it. No step looks at the field of an iterator that it closed. |
| Table 55, [[LocalName]] (§16.2.1.7) | “The name that is used to locally access the exported value from within the importing module” | From within the exporting module, as the next sentence there means: “*null* if the exported value is not locally accessible from within the module”. |
| Table 85, [[PromiseIsHandled]] (§27.2.6) | “Indicates whether the promise has ever had a fulfillment or rejection handler” | EvaluateModuleSync (§16.2.1.5.1) sets it to *true* for a promise that has none. |
| Table 70, [[Result]] of a Waiter Record (§25.4.1) | “The return value of the call.” | `Atomics.waitAsync` returns an object. For it this is what the promise in that object is resolved with. |
| Table 71, [[MostRecentLeaveEvent]] (§25.4.2) | “~empty~ if its critical section has never been entered” | Also while an agent is in it for the first time: LeaveCriticalSection (§25.4.3.7) sets the field. |
| Table 9, [[Value]] (§6.2.10) | “The value of the field.” | A PrivateElement for a method has it, too, as the column beside it says: its function. |
| Table 14, SetMutableBinding (§9.1.1) | “If _S_ is *true* and the binding cannot be set, this will throw a *TypeError* exception.” | A binding that is not initialized is a *ReferenceError*, whatever _S_ is (§9.1.1.1.5). |
| Table 14, CreateMutableBinding | “It creates a new but uninitialized mutable binding” | In an Object Environment Record (§9.1.1.2.2) the binding is a property with the value *undefined*. A note there says so. |
| Table 16, [[ThisBindingStatus]] (§9.1.1.3) | “If the value is ~lexical~, this is an \|ArrowFunction\|” | It can be an \|AsyncArrowFunction\| (§15.9.4). |
| Table 4, [[Get]] and [[Set]] (§6.1.7.2) | “If any ECMAScript code must be executed to retrieve the property value, _Receiver_ is used as the *this* value when evaluating the code.” | A trap of a Proxy (§10.5.8, §10.5.9) has its handler for that. |
| Table 3, [[Enumerable]] (§6.1.7.1) | “If *true*, the property will be enumerated by a for-in enumeration” | Not one with a Symbol for its key (§14.7.5.10.2.1). |
| Table 33, [[VisitedKeys]] (§14.7.5.10.3) | “The values that have been emitted by this iterator thus far” | The keys that are not enumerable are there too. They hide properties further up that are. |
| Table 2, Number::sameValueZero (§6.1.6) | “to test value equality, …, as in Array, Map, and Set methods”, by SameValueZero | Those of Map and Set change *-0*<sub>𝔽</sub> to *+0*<sub>𝔽</sub> (CanonicalizeKeyedCollectionKey, §24.5.1) and use SameValue. The answer is the same. |

**A program** in which the rows of Tables 14, 3, 4, 13 and 65 can be seen:

```js
const attempt = (run) => { try { return run(); } catch (error) { return error.name; } };
const keys = []; for (const key in { [Symbol()]: 1, a: 1 }) keys.push(key);
const handler = { get() { return this === handler; } };
const plain = { flags: 'g', n: 0, exec() { return this.n++ < 2 ? ['m' + this.n] : null; }, [Symbol.match]: false };
const re = /a/g; re.constructor = { [Symbol.species]: function () { return plain; } };
console.log(attempt(() => { 'use strict'; x = 1; let x; }), keys.join(), Reflect.get(new Proxy({}, handler), 'a', {}),
  attempt(() => Iterator.prototype.toArray.call({})), [...re[Symbol.matchAll]('aaa')].join());
```

**What the transcription does.** It has the steps, and a run does what they say. No step asks for what these words say. The marks of these cells name the steps with this page (`issue descriptions-in-tables`).

**What engines do.** V8, SpiderMonkey and JavaScriptCore print `ReferenceError a true TypeError m1,m2`, as the steps say (`tests/profiles/descriptions-in-tables.js`). A program can't see the other rows.

**Known elsewhere.** In the draft on the web, as we read it on Dec 29 2026, the row of [[ThisBindingStatus]] names \|AsyncArrowFunction\| too. The rows of Tables 2, 3, 4, 9, 13, 14, 33, 63, 65, 70, 71, 85, 89 and 90 are as here. The copy that we could read lacks the tables of modules. We searched for reports about [[EvaluationError]], [[CycleRoot]] and [[NoTear]], and found none.

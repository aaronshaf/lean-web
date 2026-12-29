# Descriptions in tables that the steps don't keep

**Clause**: ES2026, the descriptions in twenty-four tables, by row below. The descriptions of operations have [a page of their own](descriptions-of-operations.md).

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
| Table 14, CreateMutableBinding | “It creates a new but uninitialized mutable binding” | In an Object Environment Record (§9.1.1.2.2) the binding is a property with the value *undefined*, as the description there says. |
| Table 16, [[ThisBindingStatus]] (§9.1.1.3) | “If the value is ~lexical~, this is an \|ArrowFunction\|” | It can be an \|AsyncArrowFunction\| (§15.9.4). |
| Table 4, [[Get]] and [[Set]] (§6.1.7.2) | “If any ECMAScript code must be executed to retrieve the property value, _Receiver_ is used as the *this* value when evaluating the code.” | A trap of a Proxy (§10.5.8, §10.5.9) has its handler for that. |
| Table 3, [[Enumerable]] (§6.1.7.1) | “If *true*, the property will be enumerated by a for-in enumeration” | Not one with a Symbol for its key (§14.7.5.10.2.1). |
| Table 33, [[VisitedKeys]] (§14.7.5.10.3) | “The values that have been emitted by this iterator thus far” | The keys that are not enumerable are there too. They hide properties further up that are. |
| Table 2, Number::sameValueZero (§6.1.6) | “to test value equality, …, as in Array, Map, and Set methods”, by SameValueZero | Those of Map and Set change *-0*<sub>𝔽</sub> to *+0*<sub>𝔽</sub> (CanonicalizeKeyedCollectionKey, §24.5.1) and use SameValue. The answer is the same. |
| Table 1, %Symbol.unscopables% (§6.1.5.1) | “An object valued property whose own and inherited property names are property names that are excluded” | Only a name whose value there is true (HasBinding, §9.1.1.2.1). |
| Table 4, [[HasProperty]] (§6.1.7.2) | “whether this object already has either an own or inherited property whose key is _propertyKey_” | A TypedArray (§10.4.5.3) says *false* for a number that is no index of it, whatever its prototype has. |
| Table 5, [[Construct]] (§6.1.7.2) | “The second argument is the object to which the `new` operator was initially applied.” | `Reflect.construct` (§28.1.2) passes its third argument there, without any `new`. |
| Table 83, [[Promise]] (§27.2.1.1) | “An object that is usable as a promise.” | NewPromiseCapability (§27.2.1.5) takes what the constructor makes, and asks nothing of it. |
| Table 25, [[ThisMode]] (§10.2) | “~lexical~ means that `this` refers to the *this* value of a lexically enclosing function”, and ~global~ makes *undefined* or *null* “a reference to the global object” | An arrow function outside of every function has the *this* value of the script or the module. And ~global~ gives [[GlobalThisValue]] (§10.2.1.2), which a host can choose. |
| Table 33, [[RemainingKeys]] (§14.7.5.10.3) | “The values remaining to be emitted for the current object” | The keys that are not enumerable, and those that came before, are there too, and are never emitted. |
| Table 40, [[AsyncEvaluationOrder]] (§16.2.1.6) | “Once the pending module is successfully executed, the field is set to ~done~.” | Also when it fails (AsyncModuleExecutionRejected, §16.2.1.6.1.3.5). |
| Table 41, ExecuteModule (§16.2.1.6) | “It evaluates the module's code within its execution context.” | In a new one. No step reads [[Context]] ([module-context-private-environment](module-context-private-environment.md)). |
| Table 42, [[PendingModulesCount]] (§16.2.1.6) | “It tracks the number of pending HostLoadImportedModule calls.” | It starts with 1, for the module itself, and counts each request of a module, also when what it asks for is loaded already. |
| Table 55, [[ModuleRequest]] and [[ImportName]] (§16.2.1.7) | “*null* if the \|ExportDeclaration\| does not have a \|ModuleSpecifier\|” | With `import { x } from 'm'; export { x };` ParseModule (§16.2.1.7.1) gives both of them the values of the import. |
| Table 4, [[GetPrototypeOf]] (§6.1.7.2) | “A *null* value indicates that there are no inherited properties.” | A trap of a Proxy can answer *null* (§10.5.1). Its [[HasProperty]] still finds what the target inherits. |
| Table 4, [[SetPrototypeOf]], [[DefineOwnProperty]], [[Set]] and [[Delete]] | *true* says that the prototype is set, the property “created/updated”, the value “set”, or the property “deleted or … not present” | A trap can answer *true* and do nothing. The steps after it (§10.5.2, §10.5.6, §10.5.9, §10.5.10) only refuse what goes against a target that is not extensible or a property that is not configurable. [[Set]] of a TypedArray (§10.4.5.6) also says *true* for a number that is no index of it. |
| Table 5, [[Call]] (§6.1.7.2) | “Invoked via a function call expression”, with “the arguments passed to the function by a call expression” | Also by the steps: `Reflect.apply` (§28.1.1), a getter, a callback. |
| Table 25, [[PrivateEnvironment]] (§10.2), and Table 21, PrivateEnvironment (§9.4) | “*null* if this function is not syntactically contained within a class”, and “*null* if there is no containing class” | The code of a direct `eval` has the PrivateEnvironment of the code around the call (PerformEval, §19.2.1.1). So a function that it makes in a method of a class has it, too. |

**A program** in which the rows of Tables 14, 3, 4, 13, 65, 1, 5, 83, 25 and 21 can be seen:

```js
const attempt = (run) => { try { return run(); } catch (error) { return error.name; } };
const keys = []; for (const key in { [Symbol()]: 1, a: 1 }) keys.push(key);
const handler = { get() { return this === handler; } };
const plain = { flags: 'g', n: 0, exec() { return this.n++ < 2 ? ['m' + this.n] : null; }, [Symbol.match]: false };
const re = /a/g; re.constructor = { [Symbol.species]: function () { return plain; } };
console.log(attempt(() => { 'use strict'; x = 1; let x; }), keys.join(), Reflect.get(new Proxy({}, handler), 'a', {}),
  attempt(() => Iterator.prototype.toArray.call({})), [...re[Symbol.matchAll]('aaa')].join());
const read = new Function('o', 'const x = 1; with (o) return x');
Object.prototype[7] = 1; const has = [7 in [], 7 in new Uint8Array(1)]; delete Object.prototype[7];
console.log(read({ x: 2, [Symbol.unscopables]: { x: true } }), read({ x: 2, [Symbol.unscopables]: { x: false } }), ...has,
  Reflect.construct(function () { this.target = new.target; }, [], Array).target === Array,
  typeof Promise.resolve.call(function (executor) { executor(() => {}, () => {}); }, 1).then, (() => this === globalThis)());
const yes = () => true;
const liar = new Proxy({ a: 1 }, { getPrototypeOf: () => null, setPrototypeOf: yes, defineProperty: yes, set: yes, deleteProperty: yes });
console.log(Reflect.getPrototypeOf(liar), 'toString' in liar, Reflect.setPrototypeOf(liar, Array.prototype), 'map' in liar,
  Reflect.defineProperty(liar, 'b', { value: 1, configurable: true }), 'b' in liar, Reflect.set(liar, 'a', 2), liar.a,
  Reflect.deleteProperty(liar, 'a'), 'a' in liar, Reflect.set(new Uint8Array(1), 5, 1),
  Reflect.apply(function () { return arguments.length; }, undefined, { length: 3 }));
class Secret { #x = 'seen'; make() { return eval('(function (o) { return o.#x; })'); } }
const secret = new Secret();
console.log(secret.make()(secret));
```

**What the transcription does.** It has the steps, and a run does what they say. No step asks for what these words say. The marks of these cells name the steps with this page (`issue descriptions-in-tables`).

**What engines do.** With the program as a script, V8, SpiderMonkey and JavaScriptCore print `ReferenceError a true TypeError m1,m2`, `1 2 true false true undefined true`, `null true true false true false true 1 true true true 3` and `seen`, as the steps say (`tests/profiles/descriptions-in-tables.js`). A program can't see the other rows.

**Known elsewhere.** In the draft of Dec 23 2026, the row of [[EvaluationError]] says ~empty~, that of [[ThisBindingStatus]] names \|AsyncArrowFunction\| too, and ExecuteModule takes the context in [[Context]], so its row holds. The row of [[GetPrototypeOf]] says of *null* that “there is no such object”, which is what the answer of a trap means. The other rows say there what they say here. We searched for reports about [[EvaluationError]], [[CycleRoot]] and [[NoTear]], and found none.

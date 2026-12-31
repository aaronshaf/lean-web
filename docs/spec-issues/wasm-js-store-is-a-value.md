# The WebAssembly JavaScript Interface loses what a conversion does to the store

**Clause**: WebAssembly JavaScript Interface (Candidate Recommendation Draft of December 11 2026) §4 “associated store”, and the steps that read it before they convert a value: §5.4 `grow`, `get` and `set` of `Table`, §5.5 the setter of `value` of `Global`, §5.6 “call an Exported Function”, §5.9 the constructor of `Exception`.

**What the text says.** Each agent has an associated store, a value of the core specification. An operation of the embedding interface takes one and returns another, and the steps hand it on. `Table.prototype.grow` has

> 2. Let _store_ be the surrounding agent's associated store. […]
> 5. Let _delta64_ be ? AddressValueToU64(_delta_, _addrtype_). […]
> 8. Let _result_ be table_grow(_store_, _tableaddr_, _delta64_, _ref_). […]
> 10. Set the surrounding agent's associated store to _result_.

**The problem.** Step 5 calls the program: `valueOf` of an object can grow the same table, set a global, or run WebAssembly. All of that changes the agent's associated store, and step 10 puts a store in its place that is made of the one from before. So the changes are gone, with every address that was allocated meanwhile, although objects in the caches still have those addresses.

The same is lost where an instantiation fails. “Instantiate the core of a WebAssembly module” (§5) has

> 2. Let (_store_, _result_) be module_instantiate(_store_, _module_, _imports_).
> 3. If _result_ is error, throw an appropriate exception type: […]
> 4. Set the surrounding agent's associated store to _store_.

so step 3 ends the algorithm before step 4 keeps the store, and what a start function wrote before it trapped is gone.

**A program.**

```js
const t = new WebAssembly.Table({ initial: 2, element: "externref" });
console.log(t.grow({ valueOf() { t.grow(3); return 1; } }), t.length);
```

By the text this logs `2 3`.

**What engines do.** V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 log `5 6`: they work on the table as it is after the conversion. The same holds for the others: `set` and `get` reach an entry that the conversion of the index has made, an Exported Function sees a global that the conversion of its argument has set, and what a conversion sets in another global stays set after `Global.value` and after `new WebAssembly.Exception`. They were run on Dec 30 2026. A start function that sets an imported global to 7 and then traps leaves the 7 there in all three, run on Dec 31 2026.

**What the transcription does.** The steps stay as they are written. The host has one store for an agent, and _store_ is a word for it, whatever name a step gives it (`lean/Web/Assembly/State.lean`): each operation reads and changes the store as it is then. `grow` returns the size that `table_size` gave at step 3 by the text, which is 2; the engines return 5, the size that the table had when it grew, so step 3 comes after the conversions (`spec-data/wasm-js-api/20261211/corrections.txt`, `wasm-js-store-is-a-value`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Nobody has looked for an issue about it yet.

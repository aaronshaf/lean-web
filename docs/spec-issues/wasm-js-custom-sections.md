# Which bytes `Module.customSections` gives

**Clause**: WebAssembly JavaScript Interface (Candidate Recommendation Draft of December 11 2026) §5.1 Modules, `customSections`, step 3.3.1.

**What the text says.**

> 3. For each custom section _customSection_ of _bytes_, interpreted according to the module grammar,
>    1. Let _name_ be the `name` of _customSection_, decoded as UTF-8. […]
>    3. If _name_ equals _sectionName_ as string values,
>       1. Append a new `ArrayBuffer` containing a copy of the bytes in _bytes_ for the range matched by this customsec production to _customSections_.

**The problem.** The production `customsec` of the core specification (5.5.3) matches the whole section: its id, its size, the length of its name, the name, and what stands behind it. So a program would get all of that.

**A program.**

```js
// a custom section with the name "ab" and the bytes 1, 2, 3
const bytes = Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0, 0, 6, 2, 97, 98, 1, 2, 3);
console.log(new Uint8Array(WebAssembly.Module.customSections(new WebAssembly.Module(bytes), 'ab')[0]).join());
```

By the text this logs `0,6,2,97,98,1,2,3`.

**What engines do.** V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 log `1,2,3`: only what stands behind the name. They were run on Dec 31 2026. The suite asks for the same (`wasm/jsapi/module/customSections.any.js`).

**What the transcription does.** The buffer has the bytes behind the name (`spec-data/wasm-js-api/20261211/corrections.txt`, `wasm-js-custom-sections`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not searched yet.

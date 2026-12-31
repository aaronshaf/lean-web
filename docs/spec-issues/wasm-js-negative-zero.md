# The WebAssembly JavaScript Interface turns −0 into +0

**Clause**: WebAssembly JavaScript Interface (Candidate Recommendation Draft of December 11 2026) §5.6 Exported Functions, ToJSValue, steps 5.3 and 6.3.

**What the text says.** For a value `f32.const f32` that is no infinity and no NaN:

> 5.3. Return 𝔽(_f32_ interpreted as a mathematical value).

and the same for `f64.const`.

**The problem.** WebAssembly has two zeroes, and a mathematical value has no sign when it is 0. 𝔽(0) is +0𝔽 (ECMA-262 §6.1.6.1: “the Number value for _x_”), so read as written no program would ever get -0 from WebAssembly, although ToWebAssemblyValue hands it on: it rounds the Number itself.

**A program.**

```js
const g = new WebAssembly.Global({ value: "f64", mutable: true }, -0);
console.log(Object.is(g.value, -0));
```

By the text this is `false`.

**What engines do.** V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 log `true`, for `f32` too, and so does a function that returns its parameter of type `f32` or `f64`. They were run on Dec 30 2026.

**What the transcription does.** The two steps return the Number that the float is, `return f32` and `return f64` (`spec-data/wasm-js-api/20261211/corrections.txt`, `wasm-js-negative-zero`). An `f32` is a Number here: each value of the smaller format is one of the larger. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Nobody has looked for an issue about it yet.

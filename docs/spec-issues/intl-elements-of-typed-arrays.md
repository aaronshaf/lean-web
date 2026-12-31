# Which algorithm typed arrays share with arrays

**Clause**: ECMA-402, 13th edition, §20.5.1 (`Array.prototype.toLocaleString`), beside ECMA-262 §23.2.3.31 (`%TypedArray%.prototype.toLocaleString`).

**What the text says.** ECMA-262 has no steps for the method of typed arrays: it has the algorithm of `Array.prototype.toLocaleString`, with another length. ECMA-402 gives the method of arrays another algorithm, which hands the locales and the options on to each element. It says nothing of typed arrays.

**The problem.** So one can read that typed arrays stay with the algorithm of ECMA-262, and that each element is written without the locales and the options that a program gives. A note of ECMA-262 says what is meant: with ECMA-402 the method follows the algorithm there. But a note is no rule.

**A program.**

```js
print(new Float64Array([0]).toLocaleString("th-u-nu-thai", { minimumFractionDigits: 3 }));
```

**What the transcription does.** ECMA-262 is transcribed as it is, and ECMA-402 has nothing here that could be. In what is generated for both together, the method has the steps of ECMA-402's §20.5.1 with the length of a typed array (`spec-data/ecma402/13/corrections.txt`, `intl-elements-of-typed-arrays`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**What engines do.** All three print `๐.๐๐๐`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run on Dec 31 2026.

**Known elsewhere.** test262 asks for this in `intl402/TypedArray/prototype/toLocaleString/calls-toLocaleString-number-elements.js`. No report of the text was looked for.

# The `keys` of a setlike interface have the name of its `values`

**Clause**: Web IDL (Review Draft of September 2026) §3.7.12.4 keys, beside §3.7.12.5 values.

**What the text says.** “A `keys` data property must exist on _A_'s interface prototype object with attributes { [[Writable]]: true, [[Enumerable]]: true, [[Configurable]]: true } and whose value is the function object that is the value of the `values` property.” That one is made with the name *"values"*.

**The problem.** The sentence is clear: the two properties have one function, and its name is `values`. web-platform-tests asserts something else: `resources/idlharness.js` goes through the methods of every interface with a setlike declaration and compares the name of each function with that of its property, `keys` with *"keys"*.

**A program.**

```js
const { prototype } = CustomStateSet;
console.log(prototype.keys === prototype.values, prototype.keys.name, prototype[Symbol.iterator] === prototype.values);
```

**What engines do.** Run on Dec 31 2026:

| | Chromium 159 | Firefox 162 | WebKit 27.2 |
|---|---|---|---|
| `CustomStateSet` | *false*, `keys`, *true* | *false*, `keys`, *true* | *false*, `keys`, *true* |
| `Highlight` | *false*, `keys`, *true* | *false*, `keys`, *true* | *false*, `keys`, *true* |
| `FontFaceSet` | *false*, `keys`, *true* | *true*, `values`, *true* | *false*, `keys`, *false* |

So Firefox does as the text says in one of the three, and WebKit takes `entries` for the iterator of a `FontFaceSet`.

**What the transcription does.** `keys` has a function of its own with that name, which gives an iterator of the same values (`spec-data/webidl/2026-09/corrections.txt`, `keys-of-a-setlike`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it. The iterator stays the function of `values`, as the text says and the harness asserts.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).

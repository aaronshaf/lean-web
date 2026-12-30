# BigInts convert without a call of BigInt

**Clause**: ES2026 §7.1 Type Conversion.

**What the text says.**

> The BigInt type has no implicit conversions in the ECMAScript language; programmers must call BigInt explicitly to convert values from other types.

**The problem.** The steps convert to and from BigInts in several places where a program calls nothing:

- An element of a `BigInt64Array` or a `BigUint64Array` that is set goes through ToBigInt (§10.4.5.18 TypedArraySetElement), which takes Strings and Booleans.
- `==`, `<` and `>` between a BigInt and a String turn the String into a BigInt (§7.2.12, §7.2.13).
- `+` with a String turns the BigInt into a String.
- `BigInt.asIntN` and the methods of `Atomics` ask ToBigInt for their argument.

What is so: no Number becomes a BigInt without a call, and `1n + 1` throws a *TypeError*.

**A program.**

```js
const a = new BigInt64Array(1);
a[0] = "5";
print([typeof a[0], a[0] === 5n, 1n == "1", 2n > "1", 1n + "", BigInt.asIntN(8, "5") === 5n].join(" "));
```

**What the transcription does.** What the steps say. The mark of the sentence names this page.

**What engines do.** All three print `bigint true true true 1 true`: Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run, and so does a run here.

**Known elsewhere.** Not looked for yet.

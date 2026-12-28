# Zero times a negative number

**Clause**: ES2026 §6.1.6.1.4 Number::multiply ( _x_, _y_ ), steps 4 to 6.

**What the text says.** The clause describes itself as an operation that “performs multiplication according to the rules of IEEE 754-2019 binary double-precision arithmetic, producing the product of _x_ and _y_”. In IEEE 754 the sign of a product is negative when the signs of its operands differ, also when the product is zero. The steps have cases for *-0*𝔽 and none for *+0*𝔽:

> 4. If _x_ is *-0*𝔽, then
>    a. If _y_ is *-0*𝔽 or _y_ < *-0*𝔽, return *+0*𝔽.
>    b. Return *-0*𝔽.
> 5. If _y_ is *-0*𝔽, then
>    a. If _x_ < *-0*𝔽, return *+0*𝔽.
>    b. Return *-0*𝔽.
> 6. Return 𝔽(ℝ(_x_) × ℝ(_y_)).

**The problem.** For *+0*𝔽 and a negative number, step 6 multiplies the mathematical values, and 𝔽(0) is *+0*𝔽. The product has to be *-0*𝔽.

**A program.**

```js
1 / (0 * -5)
```

By the steps this is `Infinity`, by the rules that the clause names it is `-Infinity`.

**What the transcription does.** The transcription has the steps as they are. Run as written, `0 * -5` and `-5 * 0` are *+0*𝔽. The generated Lean has steps 4 and 5 as the text after ES2026 has them, about zeros of either sign (`corrections.txt`, `zero-times-a-negative`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists. For the other pairs of Numbers they give what the steps of ES2026 give. Division, `%` and `**` have no such case: with zeros of both signs, their steps give what engines give.

**What engines do.** All three give *-0*𝔽 for both: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. test262 asks for that in `language/expressions/multiplication/number-zero-sign.js`.

**Known elsewhere.** Fixed after ES2026 by [tc39/ecma262#4072](https://github.com/tc39/ecma262/pull/4072), “Normative: Fix the sign of zero results in Number::multiply”, merged on Dec 17 2026: steps 4 and 5 are about zeros of either sign and return -_x_, _x_, -_y_ or _y_. ecma-formal's list has it as [NumberMultiplyZeroSign](https://drcarney66.github.io/ecma-formal/errata.html#NumberMultiplyZeroSign).

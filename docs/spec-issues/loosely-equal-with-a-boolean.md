# `==` with a Boolean and an object that throws

**Clause**: ES2026 §7.2.13 IsLooselyEqual ( _x_, _y_ ), steps 9 to 12.

**What the text says.** When one side is a Boolean, the operation calls itself with a Number in its place:

> 9. If _x_ is a Boolean, return ! IsLooselyEqual(! ToNumber(_x_), _y_).
> 10. If _y_ is a Boolean, return ! IsLooselyEqual(_x_, ! ToNumber(_y_)).

With an object on the other side, that call converts the object:

> 11. If _x_ is either a String, a Number, a BigInt, or a Symbol and _y_ is an Object, return ! IsLooselyEqual(_x_, ? ToPrimitive(_y_)).

**The problem.** `!` says that a call never returns an abrupt completion. ToPrimitive runs code of the program, which can throw, and the inner call returns that. So the `!` of the outer call is wrong.

**A program.**

```js
const o = { valueOf() { throw new RangeError("from valueOf"); } };
try { true == o; } catch (e) { print(e.name); }
```

**What the transcription does.** The transcription has the steps as they are. Run as written, the program stops at the assertion that `!` stands for, and its `catch` never runs. The generated Lean has `?` for the outer call in both steps, as the text after ES2026 has it (`corrections.txt`, `loosely-equal-with-a-boolean`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists.

**What engines do.** All three print `RangeError`: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. We found no test for it in test262: its tests of `==` with objects that throw compare them with a Number or a String.

**Known elsewhere.** Reported as [tc39/ecma262#4066](https://github.com/tc39/ecma262/issues/4066) and fixed after ES2026 by [#4067](https://github.com/tc39/ecma262/pull/4067), “Editorial: Fix incorrect ! in IsLooselyEqual”, merged on Nov 8 2026.

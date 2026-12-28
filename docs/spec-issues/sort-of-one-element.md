# `sort` of an array with one element

**Clause**: ES2026 §23.1.3.30 Array.prototype.sort ( _comparator_ ), after step 3.

**What the text says.** The method reads every element, sorts what it read, and writes it back:

> 3. Let _len_ be ? LengthOfArrayLike(_obj_).
> 5. Let _sortedList_ be ? SortIndexedProperties(_obj_, _len_, _SortCompare_, ~skip-holes~).
> 8. Repeat, while _j_ < _itemCount_,
> a. Perform ? Set(_obj_, ! ToString(𝔽(_j_)), _sortedList_[_j_], *true*).

**The problem.** The text is clear, but no engine reads or writes the element when there is only one. A program sees it with a getter, a Proxy or an array that is frozen. After ES2026 the standard returns _obj_ when the length is at most 1, and test262 asks for that already.

**A program.**

```js
Object.freeze([1]).sort();
```

By the text this throws a *TypeError*, because the element is written.

**What the transcription does.** The transcription has the steps as they are. In the generated steps, the method returns _obj_ after step 3 when _len_ is at most 1 (`corrections.txt`, `sort-of-one-element`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists.

**What engines do.** All three only read `length` of such an array, and accept the program: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. With two elements they read and write as the text says. test262 asks for it in `built-ins/Array/prototype/sort/precise-length-1-no-access.js`.

**Known elsewhere.** Changed after ES2026 by [tc39/ecma262#4103](https://github.com/tc39/ecma262/pull/4103), “Normative: Ignore indexed properties when in-place sorting a length-1 array”, merged on Dec 17 2026.

# A binary Unicode property in a pattern

**Clause**: ES2026 §22.2.2.9 CompileToCharSet, the rule for `UnicodePropertyValueExpression :: LoneUnicodePropertyNameOrValue`, step 2; §22.2.2.9.8 UnicodeMatchPropertyValue ( _p_, _v_ ), step 2.

**What the text says.** `\p{X}` with one name is either a value of the property General_Category, such as `\p{Lu}`, or a binary property, such as `\p{Alphabetic}`. The rule finds out which by asking for the value:

> 2. If UnicodeMatchPropertyValue(`General_Category`, _s_) is a Unicode property value or property value alias for the General_Category (gc) property listed in PropertyValueAliases.txt, then

UnicodeMatchPropertyValue starts with

> 2. Assert: _v_ is a property value or property value alias for the Unicode property _p_ listed in PropertyValueAliases.txt.

**The problem.** The assertion is what the caller wants to know. For every binary property it is false, although the rule goes on with “Let _p_ be UnicodeMatchProperty(_rer_, _s_)” for exactly that case.

**A program.**

```js
/\p{Alphabetic}/u
```

**What the transcription does.** The transcription has both steps as they are. Read as written, a run stops at the assertion for every binary property, and for every property of strings. The generated step only asks whether _s_ is a value of General_Category (`corrections.txt`, `lone-unicode-property`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists.

**What engines do.** All three accept the pattern, and it matches the characters with the property: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run.

**Known elsewhere.** Reported upstream: [tc39/ecma262#3586](https://github.com/tc39/ecma262/issues/3586), and [#3587](https://github.com/tc39/ecma262/pull/3587), “Editorial: Fix incorrect use of UnicodeMatchPropertyValue”, would ask only whether _s_ is such a value. Both are open. ecma-formal's list has it as [LonePropertyGeneralCategoryAssert](https://drcarney66.github.io/ecma-formal/errata.html#LonePropertyGeneralCategoryAssert).

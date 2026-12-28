# Issues in the standards

Places where a standard contradicts itself, stops a run, or does not say what it means to say, found while transcribing or running it (spec 010 FR7). And places where the text is clear and some engines or test262 do something else, which a profile then does too (spec 002 FR1). Each has a page with the clause and its steps, a small program, what our transcription does, what V8, SpiderMonkey and JavaScriptCore do, and what is known about it.

**What runs.** The transcription says what the standard says, word for word. The semantics runs it as it is written, unless this column says otherwise. What is generated differently is listed in `spec-data/<standard>/<version>/corrections.txt`, and each such place is a difference from the reference with an entry in [DIFFERENCES.md](../../DIFFERENCES.md) (spec 002 FR1).

**Upstream.** The state on Dec 28 2026 of the place in tc39/ecma262:

- *fixed in the draft*: the text after ES2026 is another one there, with the pull request that changed it. “The draft” here and in the pages is that of commit db75a09a, of Dec 23 2026.
- *changed in the draft*: the same, where the text of ES2026 is clear and what it asks for became something else.
- *the text is right*: an engine does something else, and the draft says what ES2026 says.
- *reported, open*: an issue or a pull request is about it, and the draft still has the text.
- *reported, closed without a change*: there was one, and the draft still has the text.
- *not reported*: we searched the issues and pull requests by keyword and found none, so one with other words can have escaped us. We report nothing ourselves without a decision about it (spec 002 FR8).

| Page | Clause (ES2026) | What it is | What runs | Upstream |
|---|---|---|---|---|
| [annex-b-modifier-errors](annex-b-modifier-errors.md) | §22.2.1.1, §B.1.2 | The early errors for modifiers in a group are missing for Annex B's patterns | the same rules for those | not reported |
| [annex-b-quantified-assertion](annex-b-quantified-assertion.md) | §B.1.2.5 CompileSubpattern | A rule asks for CompileAtom of a node that only has CompileAssertion | a rule that takes the one for the other | not reported |
| [async-block-start-awaits](async-block-start-awaits.md) | §27.7.5.2 AsyncBlockStart | An assertion that is false for every async function that awaits | step 7 corrected | reported, open ([#3435](https://github.com/tc39/ecma262/issues/3435), [#2962](https://github.com/tc39/ecma262/pull/2962)) |
| [atomics-after-a-resize](atomics-after-a-resize.md) | §25.4.3.4 RevalidateAtomicAccess | Only the first byte of an element is looked for in a buffer that became shorter | step 5 corrected: the whole element | fixed in the draft ([#3926](https://github.com/tc39/ecma262/pull/3926)) |
| [atomics-error-after-a-resize](atomics-error-after-a-resize.md) | §25.4.3.4 RevalidateAtomicAccess | V8 and JavaScriptCore throw another error than the text says for an element that is gone | by profile: a *TypeError* for those two | the text is right |
| [atomics-wait-timeout](atomics-wait-timeout.md) | §25.4.3.14 DoWait, §25.4.3.11 SuspendThisAgent | Nothing tells a timeout from a notification when an agent waits | step 8 of SuspendThisAgent corrected: *"timed-out"* | not reported |
| [await-in-field-initializers](await-in-field-initializers.md) | §15.7 the production of `FieldDefinition` | `await` and `yield` are allowed in a field's initializer, whose function is neither async nor a generator | the production corrected: they are not | reported, open ([#2437](https://github.com/tc39/ecma262/issues/2437), [#3333](https://github.com/tc39/ecma262/issues/3333)) |
| [backslash-c-in-a-class](backslash-c-in-a-class.md) | §B.1.2 the production of `ClassAtomNoDash` | Annex B accepts `[\c]` with the flag `u` too | the production corrected: without the flag only | not reported |
| [built-in-async-functions](built-in-async-functions.md) | §10.3.3 BuiltinCallOrConstruct | The promise of `Array.fromAsync` is resolved with *undefined* | step 10.b.iii corrected: with the array | fixed in the draft ([#4074](https://github.com/tc39/ecma262/pull/4074)) |
| [control-letter-in-a-range](control-letter-in-a-range.md) | §B.1.2.3 IsCharacterClass | No answer for `\c1` at an end of a range | a rule added: *false* | not reported |
| [duplicate-parameters-with-rest](duplicate-parameters-with-rest.md) | §15.1.1 early errors of parameter lists | The rule against a duplicate name is missing for lists with a rest parameter or a trailing comma | the rule added for them | reported, open ([#4068](https://github.com/tc39/ecma262/issues/4068), [#4069](https://github.com/tc39/ecma262/pull/4069)) |
| [function-in-a-block-value](function-in-a-block-value.md) | §10.2.11, §16.1.7, §19.2.1.3, for §B.3.2 | A function declaration in a block returns `unused`, which is no value | `empty` in the three places | not reported |
| [functions-of-one-name-in-a-block](functions-of-one-name-in-a-block.md) | §B.3.2, in the same three clauses | Two functions of one name in a block stand in the way of each other | the question asked about all of them at once | not reported |
| [growable-shared-array-buffer](growable-shared-array-buffer.md) | §25.2.2.1 AllocateSharedArrayBuffer | A block is passed where a buffer is asked for, so no growable SharedArrayBuffer can be made | step 9.c corrected: a Record with the block | reported, closed without a change ([#4023](https://github.com/tc39/ecma262/pull/4023)) |
| [iterator-tag-function-names](iterator-tag-function-names.md) | §27.1.3.3.14 `Iterator.prototype [ %Symbol.toStringTag% ]` | Two built-in functions whose *"name"* the text does not give | the name that the other such functions have | reported, open ([#3621](https://github.com/tc39/ecma262/pull/3621)) |
| [labelled-function-in-a-block](labelled-function-in-a-block.md) | §B.3.2, in the same three clauses; §8.2.4, §8.2.5 | A function with a label is not one of the functions of its block | labels change nothing, in the five places | not reported |
| [last-index-inside-a-pair](last-index-inside-a-pair.md) | §22.2.7.2 RegExpBuiltinExec | With `u` or `v`, a match that starts before the place its Record names | the text: a wrong index, or a stop at an assertion. The engines differ | fixed in the draft ([#4111](https://github.com/tc39/ecma262/pull/4111)) |
| [lone-general-category](lone-general-category.md) | §22.2.2.9 CompileToCharSet | `\p{Lu}` is not case folded with the flags `v` and `i`, and `\p{gc=Lu}` is | step 2.a corrected: folded like the other | reported, open ([#4006](https://github.com/tc39/ecma262/issues/4006)) |
| [lone-unicode-property](lone-unicode-property.md) | §22.2.2.9 CompileToCharSet, §22.2.2.9.8 UnicodeMatchPropertyValue | An assertion that is false for every binary property in a pattern | step 2 corrected: only the question | reported, open ([#3586](https://github.com/tc39/ecma262/issues/3586), [#3587](https://github.com/tc39/ecma262/pull/3587)) |
| [loosely-equal-with-a-boolean](loosely-equal-with-a-boolean.md) | §7.2.13 IsLooselyEqual | `!` on a call that can throw | steps 9 and 10 corrected: `?` | fixed in the draft ([#4067](https://github.com/tc39/ecma262/pull/4067)) |
| [module-context-private-environment](module-context-private-environment.md) | §16.2.1.7.3.2 ExecuteModule | A component of the module's execution context that no step sets | what Table 25 says the component is without a class: *null* | fixed in the draft ([#2886](https://github.com/tc39/ecma262/pull/2886), [#4083](https://github.com/tc39/ecma262/pull/4083)) |
| [private-names-in-new-function](private-names-in-new-function.md) | §20.2.1.1.1 CreateDynamicFunction | No rule is against a private name that no class declares in the body of `new Function` | step 24 corrected: it is a *SyntaxError* | not reported |
| [split-by-nothing](split-by-nothing.md) | §22.1.3.23 `String.prototype.split` | Code units where language values are needed | step 10 corrected: Strings of one code unit | not reported |
| [zero-times-a-negative](zero-times-a-negative.md) | §6.1.6.1.4 Number::multiply | `0 * -5` is *+0* by the steps, and *-0* by the rules that the clause names | steps 4 and 5 corrected | fixed in the draft ([#4072](https://github.com/tc39/ecma262/pull/4072)) |

A public list with the same purpose is that of [ecma-formal](https://drcarney66.github.io/ecma-formal/errata.html), a transcription of ECMA-262 into another formal language; a page names its entry when it has one for the same place. The pages here are written from the standard's text and from runs of our own.

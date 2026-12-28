# Issues in the standards

Places where a standard contradicts itself, stops a run, or does not say what it means to say, found while transcribing or running it (spec 010 FR7). Each has a page with the clause and its steps, a small program, what our transcription does, and what engines do. None of them is reported by us to the standard's editors: that needs a decision of its own (spec 002 FR8). “The draft” in a page is the text of tc39/ecma262 at commit db75a09a, of Dec 23 2026, and its issues and pull requests were searched on Dec 28 2026.

The transcription says what the standard says, word for word, and the semantics runs it as it is written, unless the last column says otherwise. What is generated differently is listed in `spec-data/<standard>/<version>/corrections.txt`. Each such place is a difference from the reference: it needs vjeux's approval and an entry in [DIFFERENCES.md](../../DIFFERENCES.md) (spec 002 FR1).

| Page | Clause (ES2026) | What it is | What runs |
|---|---|---|---|
| [annex-b-modifier-errors](annex-b-modifier-errors.md) | §22.2.1.1, §B.1.2 | The early errors for modifiers in a group are missing for Annex B's patterns | the text: such patterns are accepted |
| [annex-b-quantified-assertion](annex-b-quantified-assertion.md) | §B.1.2.5 CompileSubpattern | A rule asks for CompileAtom of a node that only has CompileAssertion | the text: the run stops there |
| [async-block-start-awaits](async-block-start-awaits.md) | §27.7.5.2 AsyncBlockStart | An assertion that is false for every async function that awaits | step 7 corrected |
| [atomics-wait-timeout](atomics-wait-timeout.md) | §25.4.3.14 DoWait | Nothing tells a timeout from a notification when an agent waits | the text: `Atomics.wait` returns *"ok"* after a timeout |
| [await-in-field-initializers](await-in-field-initializers.md) | §15.7 the production of `FieldDefinition` | `await` and `yield` are allowed in a field's initializer, whose function is neither async nor a generator | the text: accepted, and the run stops when an object is made |
| [built-in-async-functions](built-in-async-functions.md) | §10.3.3 BuiltinCallOrConstruct | The promise of `Array.fromAsync` is resolved with *undefined* | step 10.b.iii corrected: with the array |
| [duplicate-parameters-with-rest](duplicate-parameters-with-rest.md) | §15.1.1 early errors of parameter lists | The rule against a duplicate name is missing for lists with a rest parameter or a trailing comma | the rule added for them |
| [function-in-a-block-value](function-in-a-block-value.md) | §10.2.11, §16.1.7, §19.2.1.3, for §B.3.2 | A function declaration in a block returns `unused`, which is no value | `empty` in the three places |
| [functions-of-one-name-in-a-block](functions-of-one-name-in-a-block.md) | §B.3.2, in the same three clauses | Two functions of one name in a block stand in the way of each other | the question asked about all of them at once |
| [iterator-tag-function-names](iterator-tag-function-names.md) | §27.1.3.3.14 `Iterator.prototype [ %Symbol.toStringTag% ]` | Two built-in functions whose *"name"* the text does not give | the name that the other such functions have |
| [labelled-function-in-a-block](labelled-function-in-a-block.md) | §B.3.2, in the same three clauses; §8.2.4, §8.2.5 | A function with a label is not one of the functions of its block | labels change nothing, in the five places |
| [last-index-inside-a-pair](last-index-inside-a-pair.md) | §22.2.7.2 RegExpBuiltinExec | With `u` or `v`, a match that starts before the place its Record names | the text: a wrong index, or a stop at an assertion. The engines differ |
| [lone-general-category](lone-general-category.md) | §22.2.2.9 CompileToCharSet | `\p{Lu}` is not case folded with the flags `v` and `i`, and `\p{gc=Lu}` is | the text |
| [lone-unicode-property](lone-unicode-property.md) | §22.2.2.9 CompileToCharSet, §22.2.2.9.8 UnicodeMatchPropertyValue | An assertion that is false for every binary property in a pattern | the text: the run stops there |
| [loosely-equal-with-a-boolean](loosely-equal-with-a-boolean.md) | §7.2.13 IsLooselyEqual | `!` on a call that can throw | steps 9 and 10 corrected: `?` |
| [module-context-private-environment](module-context-private-environment.md) | §16.2.1.7.3.2 ExecuteModule | A component of the module's execution context that no step sets | what Table 25 says the component is without a class: *null* |
| [private-names-in-new-function](private-names-in-new-function.md) | §20.2.1.1.1 CreateDynamicFunction | No rule is against a private name that no class declares in the body of `new Function` | step 24 corrected: it is a *SyntaxError* |
| [split-by-nothing](split-by-nothing.md) | §22.1.3.23 `String.prototype.split` | Code units where language values are needed | step 10 corrected: Strings of one code unit |
| [zero-times-a-negative](zero-times-a-negative.md) | §6.1.6.1.4 Number::multiply | `0 * -5` is *+0* by the steps, and *-0* by the rules that the clause names | steps 4 and 5 corrected |

A public list with the same purpose is that of [ecma-formal](https://drcarney66.github.io/ecma-formal/errata.html), a transcription of ECMA-262 into another formal language; a page names its entry when it has one for the same place. The pages here are written from the standard's text and from runs of our own.

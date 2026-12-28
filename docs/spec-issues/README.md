# Issues in the standards

Places where a standard contradicts itself, stops a run, or does not say what it means to say, found while transcribing or running it (spec 010 FR7). Each has a page with the clause and its steps, a small program, what our transcription does, and what engines do. None of them is reported by us to the standard's editors: that needs a decision of its own (spec 002 FR8).

The transcription says what the standard says, word for word, and the semantics runs it as it is written, unless the last column says otherwise. An answer that differs from the standard's text is a difference from the reference: it needs vjeux's approval and an entry in [DIFFERENCES.md](../../DIFFERENCES.md) (spec 002 FR1).

| Page | Clause (ES2026) | What it is | What runs |
|---|---|---|---|
| [async-block-start-awaits](async-block-start-awaits.md) | §27.7.5.2 AsyncBlockStart | An assertion that is false for every async function that awaits | the text: the run stops there |
| [await-in-field-initializers](await-in-field-initializers.md) | §15.7 the production of `FieldDefinition` | `await` and `yield` are allowed in a field's initializer, whose function is neither async nor a generator | the text: accepted, and the run stops when an object is made |
| [duplicate-parameters-with-rest](duplicate-parameters-with-rest.md) | §15.1.1 early errors of parameter lists | The rule against a duplicate name is missing for lists with a rest parameter or a trailing comma | the text: such programs are accepted |
| [module-context-private-environment](module-context-private-environment.md) | §16.2.1.7.3.2 ExecuteModule | A component of the module's execution context that no step sets | what Table 25 says the component is without a class: *null* |
| [iterator-tag-function-names](iterator-tag-function-names.md) | §27.1.3.3.14 `Iterator.prototype [ %Symbol.toStringTag% ]` | Two built-in functions whose *"name"* the text does not give | the name that the other such functions have |

A public list with the same purpose is that of [ecma-formal](https://drcarney66.github.io/ecma-formal/errata.html), a transcription of ECMA-262 into another formal language; a page names its entry when it has one for the same place. The pages here are written from the standard's text and from runs of our own.

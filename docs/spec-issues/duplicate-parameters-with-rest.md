# Duplicate parameters before a rest parameter or a trailing comma

**Clause**: ES2026 §15.1.1, the early errors of parameter lists.

**What the text says.** A parameter list that is not simple must not have a name twice:

> FormalParameters : FormalParameterList
> - It is a Syntax Error if IsSimpleParameterList of |FormalParameterList| is *false* and the BoundNames of |FormalParameterList| contains any duplicate elements.

The note under it says so for every such list: “Multiple occurrences of the same |BindingIdentifier| in a |FormalParameterList| is only allowed for functions which have simple parameter lists and which are not defined in strict mode code.”

**The problem.** The rule is for one of the forms a parameter list has. A list with a rest parameter, or with a comma after the last parameter, matches another alternative of |FormalParameters|, and no rule is given for those. Read as written, functions outside strict mode code can have a name twice there. The rule and the note disagree. Arrow functions and methods are not concerned: |UniqueFormalParameters| refuses every duplicate.

**A program.** Each line is a program of its own.

```js
function f(a, ...a) {}
function g(...[a, a]) {}
function h(a = 0, a,) {}
```

**What the transcription does.** The transcription has the one rule, and the semantics accepts the three programs outside strict mode code.

**What engines do.** Node 26.15.1 (V8 14.6) refuses all three with a *SyntaxError*. test262 asks for the same in `language/statements/function/params-duplicates-rest.js`, `rest-params-duplicates.js`, `rest-params-dstr-duplicates.js` and `dflt-params-duplicates-trailing-comma.js`, and has tests of the same names for async functions, function expressions and generators. Those we have run, for functions and async functions, fail outside strict mode.

**Known elsewhere.** [tc39/ecma262#4068](https://github.com/tc39/ecma262/issues/4068) reports it, and [#4069](https://github.com/tc39/ecma262/pull/4069), which its author calls a normative change, proposes a rule for all the forms. Both are open.

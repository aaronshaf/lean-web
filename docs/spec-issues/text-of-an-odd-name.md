# The text of a built-in function whose name is no property name

**Clause**: ES2026 §20.2.3.5 Function.prototype.toString, step 3, with §10.2.9 SetFunctionName and the additional properties of the RegExp constructor (RegExp Legacy Features).

**What the text says.** The text of a built-in function has to do two things:

> The representation must have the syntax of a |NativeFunction|. Additionally, if _func_ has an [[InitialName]] internal slot and _func_.[[InitialName]] is a String, the portion of the returned String that would be matched by |NativeFunctionAccessor?| |PropertyName| must be _func_.[[InitialName]].

[[InitialName]] is the name that the function was made with, for a getter with or without `get ` in front of it: §10.2.9 leaves that to the implementation.

**The problem.** Both hold only for a name that is a |PropertyName|. RegExp Legacy Features has getters for `$&`, `$+`, `` $` `` and `$'`, and these names are none: `function get $&() { [native code] }` does not have the syntax, and a text that has it can not have this name.

**A program.**

```js
Object.getOwnPropertyDescriptor(RegExp, "$&").get.toString();
```

**What engines do.** All three write the name: `function get $&() {` in V8, and `function $&() {` in SpiderMonkey and JavaScriptCore, which leave `get` away there. `$*` of JavaScriptCore is such a name, too. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

test262 asks for the syntax of every function that can be reached from the global object, in `built-ins/Function/prototype/toString/built-in-function-object.js`. All three fail it: V8 before it gets there, at a function of its own.

**What the transcription does.** The step is as it is, and the text of the function is the profile's. With the profiles `test262` and `strict-spec` it has the syntax, and no name where the name is no |PropertyName|: `function () { [native code] }`. The profiles of the engines write what their engines write, name and all. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Not reported. A quoted name in the text, `function get "$&"() { … }`, would do both if the sentence spoke of the value of the |PropertyName|.

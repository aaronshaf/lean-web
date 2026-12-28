# The accessor functions of `Iterator.prototype[%Symbol.toStringTag%]` have no name

**Clause**: ES2026 §27.1.3.3.14.1 `get Iterator.prototype [ %Symbol.toStringTag% ]` and §27.1.3.3.14.2 `set Iterator.prototype [ %Symbol.toStringTag% ]`, with §18.

**What the text says.** §18 says where the *"name"* of a built-in function comes from when its property key is a Symbol:

> The value of the *"name"* property is explicitly specified for each built-in functions whose property key is a Symbol value.

**The problem.** The clauses of these two functions do not specify it. All the other functions with a Symbol for a key do, for example “The value of the *"name"* property of this function is *"get [Symbol.species]"*.”

**A program.**

```js
const { get, set } = Object.getOwnPropertyDescriptor(Iterator.prototype, Symbol.toStringTag);
print(get.name, "/", set.name);
```

**What the transcription does.** The generator gives them the names `get [Symbol.toStringTag]` and `set [Symbol.toStringTag]`. §18 has the prefix of an accessor function passed to CreateBuiltinFunction, and SetFunctionName (§10.2.9) makes these names of such a prefix and such a key. The text gives no other name that this one could differ from.

**What engines do.** Node 26.15.1 (V8 14.6) has the same two names. We found no test for them in test262.

**Known elsewhere.** [tc39/ecma262#3621](https://github.com/tc39/ecma262/pull/3621), open, adds the two missing sentences, with the same names.

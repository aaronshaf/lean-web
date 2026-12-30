# What the overview says of constructors and of TypedArrays

**Clause**: ES2026 §4.3 ECMAScript Overview and §4.3.1 Objects.

**What the text says.** §4 is “a non-normative overview”, and §4.3 says of itself that it “is not part of the standard proper”. It says this of the built-in objects:

> […] objects that are indexed collections of values including `Array` and nine different kinds of Typed Arrays whose elements all have a specific numeric data representation […]

And of constructors:

> Each constructor is a function that has a property named *"prototype"* that is used to implement prototype-based inheritance and shared properties.

> Every object created by a constructor has an implicit reference (called the object's prototype) to the value of its constructor's *"prototype"* property.

**The problem.** The clauses that define these things say something else.

- There are twelve kinds of TypedArrays (§23.2, Table 67): the two for BigInts and Float16Array came later than the sentence.
- Two kinds of constructors have no *"prototype"*: the Proxy constructor “does not have a *"prototype"* property” (§28.2.2), and of what `bind` gives the text says the same (§20.2.3.2).
- What `new` makes has another prototype when the constructor has no *"prototype"* or one that is no object, and when `Reflect.construct` is given another constructor in its third argument (§10.1.14, §28.1.2).

**A program.**

```js
const isTyped = (name) => name.endsWith("Array") && Object.getPrototypeOf(globalThis[name]) === Object.getPrototypeOf(Int8Array);
print(Object.getOwnPropertyNames(globalThis).filter(isTyped).length);
print(Object.hasOwn(Proxy, "prototype"), Object.hasOwn(function () {}.bind(), "prototype"));
print(Object.getPrototypeOf(Reflect.construct(Object, [], Array)) === Array.prototype);
function F() {}
F.prototype = 1;
print(Object.getPrototypeOf(new F()) === Object.prototype);
```

**What the transcription does.** What the clauses that define them say. No step of ours comes from the overview.

**What engines do.** All three print `12`, `false false`, `true` and `true`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run.

**Known elsewhere.** We searched the web by keyword and found nothing about these sentences. The draft of Dec 23 2026 has all three.

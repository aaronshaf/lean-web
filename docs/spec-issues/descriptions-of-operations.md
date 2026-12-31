# Descriptions of operations that their steps don't keep

**Clause**: ES2026, the descriptions of twenty-four operations, and one of the draft of Dec 23 2026, by row below. Those in tables have [a page of their own](descriptions-in-tables.md).

**What the text says.** Under the heading of an operation, a sentence says what it does. For these, the steps under it say something else, or the sentence leaves out a case.

| Operation | What its description says | What its steps do |
|---|---|---|
| PromiseResolve (§27.2.4.7.1) | “It returns a new promise resolved with _x_.” | It returns _x_ itself when that is a promise whose *"constructor"* is _C_. |
| EncodeForRegExpEscape (§22.2.5.1.1) | “If _cp_ is white space or an ASCII punctuator, the returned value is an escape sequence. Otherwise, the returned value is a String representation of _cp_ itself.” | `_` is returned as it is. A line terminator and a lone surrogate are none of these, and are escaped. |
| HasBinding of an Object Environment Record (§9.1.1.2.1) | “It determines if its associated binding object has a property whose name is _N_.” | For a `with` statement it is also *false* when the %Symbol.unscopables% of the object excludes the name. |
| GetPrototypeFromConstructor (§10.1.14), OrdinaryCreateFromConstructor (§10.1.13) | The [[Prototype]] is retrieved from the constructor's *"prototype"* property, “if it exists” | If its value is an Object. With `f.prototype = 5` the intrinsic is used. |
| AllocateTypedArray (§23.2.5.1.1) | “If the _length_ argument is passed, an ArrayBuffer of that length is also allocated” | Its length is the product of _length_ and the size of an element (AllocateTypedArrayBuffer, §23.2.5.1.6). |
| IsLessThan (§7.2.12) | “*undefined* (which indicates that at least one operand is *NaN*)” | Also for a BigInt beside a String that says none: `2n > '1.5'`. |
| TV (§12.9.6.1) | “A template literal component is interpreted by TV as a value of the String type.” | It is *undefined* for one with an escape sequence that is none, as the heading says. |
| SetMutableBinding of a Declarative and of a Global Environment Record (§9.1.1.1.5, §9.1.1.4.5) | A *TypeError* for an immutable binding when “_S_ is *true*” | Also without _S_ when the binding is a strict one, as that of a `const` is. |
| GetBindingValue of a Global Environment Record (§9.1.1.4.6) | “if it does not or is not currently writable, error handling is determined by _S_” | No step asks whether the property is writable. |
| LengthOfArrayLike (§7.3.18) | “It returns the value of the *"length"* property of an array-like object.” | It returns what ToLength makes of that value. |
| ToIntegerOrInfinity (§7.1.5) | An “integer representing its Number value with fractional part truncated, or to +∞ or -∞ when that Number value is infinite” | *NaN* becomes 0. |
| IsTypedArrayOutOfBounds (§10.4.5.14), IsArrayBufferViewOutOfBounds (§10.4.5.19) | It checks “if any of the object's numeric properties reference a value at an index not contained within the underlying buffer's bounds”, and the second one says it much the same | Also *true* for an array without any, when its buffer is detached, or ends before the array starts. |
| HostEnsureCanCompileStrings of the draft (§19.2.1.2 there) | _bodyString_ and _codeString_ are “the string passed to an `eval` call”, and _bodyArg_ is “the final parameter passed to one of the Function constructors” | When `eval` gets an object that HostGetCodeForEval (§19.2.1.3 there) has code for, the two are that code. `new Function()` passes no parameter, and _bodyArg_ is the empty String. |
| CreateDynamicFunction (§20.2.1.1.1) | “_newTarget_ is the constructor that `new` was initially applied to.” | `Reflect.construct` (§28.1.2) passes another one, without any `new`. In a call of `Function` it is *undefined*. |
| ToBigInt (§7.1.13) | It “throws if an implicit conversion from Number would be required” | Also for *undefined*, *null*, a Symbol, and a String that is no BigInt. |
| Evaluate of a Cyclic Module Record (§16.2.1.6.1.3) | “Future invocations of Evaluate on any module in the component return the same Promise.” | Not when a module throws before the component is through InnerModuleEvaluation (§16.2.1.6.1.3.1). Its modules keep an ~empty~ [[CycleRoot]] then, so each gets a Promise of its own. After a later error, behind an `await`, the words hold. |
| MakeBasicObject (§7.3.1) | “It is the source of all ECMAScript objects that are created algorithmically” | CreateBuiltinFunction (§10.3.4) makes a function without it. |
| CreateImmutableBinding of a Global Environment Record (§9.1.1.4.3) | “A binding must not already exist in this Environment Record for _N_.” | Only its [[DeclarativeRecord]] is asked. A property of the global object can have the name: `const parseFloat = 1` is allowed. |
| CreateImportBinding (§9.1.1.5.5) | “_N2_ is the name of a binding that exists in _M_'s Module Environment Record” | _M_ may have no environment yet. The assertion says so: “When _M_.[[Environment]] is instantiated, it will have a direct binding for _N2_.” |
| DeletePropertyOrThrow (§7.3.9) | “It throws an exception if the property is not configurable.” | Whenever [[Delete]] says *false*. An element of a TypedArray is configurable, and can't be deleted (§10.4.5.7). |
| CreateGlobalVarBinding (§9.1.1.4.16) | “If a binding already exists, it is reused” | Only an own property of the global object is. `var toString` makes a new one, *undefined*, that hides the inherited one. |
| InstanceofOperator (§13.10.2) | “determining whether the value of _target_'s *"prototype"* property is present in _V_'s prototype chain” | For a bound function, which has none, the function that it is bound to is asked (OrdinaryHasInstance, §7.3.21). |

**A program** in which these can be seen, but for GetBindingValue, IsArrayBufferViewOutOfBounds, HostEnsureCanCompileStrings, Evaluate, MakeBasicObject and CreateImportBinding:

```js
const attempt = (run) => { try { return run(); } catch (error) { return error.name; } };
const promise = Promise.resolve(1), parseFloat = 1, f = function () {}, buffer = new ArrayBuffer(8, { maxByteLength: 8 });
f.prototype = 5;
const none = new Uint8Array(buffer, 8, 0); buffer.resize(4);
console.log(Promise.resolve(promise) === promise, RegExp.escape('_') + RegExp.escape('\u2028') + RegExp.escape('\ud800'),
  new Function('o', 'const x = 1; with (o) return x')({ x: 2, [Symbol.unscopables]: { x: true } }),
  Object.getPrototypeOf(Reflect.construct(Map, [], f)) === Map.prototype, new Uint16Array(4).buffer.byteLength,
  2n > '1.5', 2n <= '1.5', ((strings) => strings[0])`\u{}`, attempt(() => { promise = 1; }),
  attempt(new Function('const c = 1; c = 2;')), Array.prototype.slice.call({ length: '2.7' }).length, 'abc'.at(NaN),
  attempt(() => none.fill(1)), Object.getPrototypeOf(Reflect.construct(Function, [], Array)) === Array.prototype,
  attempt(() => BigInt.asIntN(8, undefined)), attempt(() => BigInt.asIntN(8, 'x')), typeof parseFloat);
const bytes = new Uint8Array(1);
const inherited = typeof toString;
(0, eval)('var toString');
const F = function () {};
const bound = Object.setPrototypeOf(F.bind(), null);
console.log(Object.getOwnPropertyDescriptor(bytes, 0).configurable, attempt(() => Array.prototype.pop.call(bytes)), inherited,
  typeof toString, 'prototype' in bound, new F() instanceof bound);
```

**What the transcription does.** It has the steps, and a run does what they say. The marks of these descriptions name this page (`issue descriptions-of-operations`).

**What engines do.** V8, SpiderMonkey and JavaScriptCore print `true _\u2028\ud800 1 true 8 false false undefined TypeError TypeError 2 a TypeError true TypeError SyntaxError number` and `true TypeError function undefined false true`, as the steps say (`tests/profiles/descriptions-of-operations.js`).

**Known elsewhere.** In the draft of Dec 23 2026, four of these descriptions are other ones, and hold: PromiseResolve (“either a new promise resolved with _resolution_, or _resolution_ itself if it is a promise whose *"constructor"* property is _ctor_”), EncodeForRegExpEscape (“either an escape sequence or the UTF-16 encoding of _codePoint_”), IsLessThan (“the operands could not be coerced to comparable values of the same numeric type”) and GetBindingValue, which no longer speaks of what is writable. The others say there what they say here.

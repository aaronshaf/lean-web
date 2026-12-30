# What the text says of instances and functions, and their steps don't keep

**Clause**: ES2026, sentences outside of descriptions of operations, by row below. The descriptions have [a page of their own](descriptions-of-operations.md).

**What the text says.** These sentences say what an object of a built-in constructor is like, or a function. For the rows here the steps say something else, or the words leave out a case.

| Sentences | What the text says | What the steps do |
|---|---|---|
| Boolean, Number, String, Date, RegExp, Array, Map, Set, WeakMap, WeakSet, WeakRef, FinalizationRegistry, ArrayBuffer, SharedArrayBuffer, DataView, Promise, Error, _NativeError_, AggregateError and _TypedArray_ instances (§20.3.4, §20.5.4, §20.5.6.4, §20.5.7.4, §21.1.4, §21.4.5, §22.1.4, §22.2.8, §23.1.4, §23.2.8, §24.1.4, §24.2.5, §24.3.4, §24.4.4, §25.1.7, §25.2.6, §25.3.5, §26.1.5, §26.2.4, §27.2.6) | They “inherit properties from the … prototype object” | The [[Prototype]] is the value of *"prototype"* of the NewTarget when that is an object (GetPrototypeFromConstructor, §10.1.14), and `Reflect.construct` (§28.1.2) takes any constructor for it. `Object.setPrototypeOf` changes it later, too. |
| Generator and AsyncGenerator instances (§27.5, §27.5.1, §27.6, §27.6.1) | They “directly inherit properties from the initial value of the *"prototype"* property” of the function, “indirectly inherit properties from %GeneratorPrototype%”, and each “conforms to both the iterator interface and the iterable interface” | From the value that the property has at the call. A program can set it, and then such an object may have no `next`. |
| Object constructor (§20.1.1) | It “creates a new ordinary object when called as a constructor” | `new Object(x)` returns _x_ when that is an object, and for a String it makes a String exotic object. |
| Constructors in an `extends` clause (the constructor of each kind of object of the first row but Generators, and Function, GeneratorFunction, AsyncGeneratorFunction and AsyncFunction: 24 sentences) | “Subclass constructors that intend to inherit the specified … behaviour must include a `super` call to the … constructor to create and initialize the subclass instance” | A class without a constructor has none, and its default constructor calls Construct itself (ClassDefinitionEvaluation, §15.7.14). A constructor can return `Reflect.construct(Map, args, new.target)`, which makes the same object. |
| Function instances, *"prototype"* (§20.2.4.3) | “Function instances that can be used as a constructor have a *"prototype"* property”, with [[Writable]]: *true* | A bound function has none and can be used as a constructor, as the note there says. For a class [[Writable]] is *false* (ClassDefinitionEvaluation, §15.7.14). |
| Function instances, *"length"* and *"name"* (§20.2.4.1, §20.2.4.2) | “an integral Number”, “a String” | `bind` takes *+∞*<sub>𝔽</sub> over from the *"length"* of its target (§20.2.3.2). A static element of a class called `name` or `length` replaces the property with any value. |
| The Undefined Type (§6.1.1) | “Any variable that has not been assigned a value has the value *undefined*.” | A variable of `let`, `const` or `class` has no value before its declaration is evaluated, and reading it is a *ReferenceError* (§9.1.1.1.6). |
| Fixed-length ArrayBuffer (§25.1.2) | Its “byte length cannot change after creation” | DetachArrayBuffer (§25.1.3.5) sets it to 0. `transfer` detaches (§25.1.6.8). |
| Detached ArrayBuffers (§25.1.7) | “all operators to access or modify data contained in the ArrayBuffer instance will fail” | `x[0]` gives *undefined* and `x[0] = 1` does nothing, without an error (§10.4.5.17, §10.4.5.18). Methods of DataView and Atomics throw. |
| Methods of String.prototype (§22.1.3) | “Unless explicitly stated otherwise, the methods … are not generic”, and their *this* value “must be either a String value or an object that has a [[StringData]] internal slot” | Seven methods have no note that says “intentionally generic”, and take any value but *undefined* and *null*: `at`, `isWellFormed`, `padEnd`, `padStart`, `replaceAll`, `toWellFormed` and `[%Symbol.iterator%]`. Only `toString` and `valueOf` ask for a String. |

**A program.** `tests/profiles/what-instances-are.js` has one line for each row.

**What the transcription does.** What the steps say. The mark of each sentence names this page beside the steps.

**What engines do.** What the steps say: Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 print the same lines, and so does a run here.

**Known elsewhere.** We searched the web on Dec 30 2026 for the sentences about instances, about generators and about `super`, and found nothing. The draft of Dec 23 2026 still has them.

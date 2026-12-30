# The slots of a `DOMException` are said to be its prototype's, and the exceptions that inherit from it get none

**Clause**: Web IDL (Review Draft of September 2026) §3.8 Platform objects implementing interfaces, "internally create a new object implementing the interface", step 5; §3.14.1 `DOMException` custom bindings; §4.4 `DOMException`, the serialization and deserialization steps.

**What the text says.** The steps that create a platform object have

> 5. If _interface_ is `DOMException`, append [[ErrorData]] to _slots_.

and §3.14.1 says of the interface prototype object for `DOMException`: “It also has [[ErrorData]] and [[Stack]] slots, like all built-in exceptions.” The serialization steps of a `DOMException` read its [[Stack]].

**The problem.** There are three.

1. An object of an interface that inherits from `DOMException`, such as `QuotaExceededError`, gets no [[ErrorData]], and is no error for `Error.isError`. Its serialization steps run those of `DOMException`, so it has a [[Stack]] as well.
2. No step gives any object a [[Stack]], and ECMA-262 (ES2026) has no such slot: the built-in exceptions have [[ErrorData]] alone.
3. By the words, “it” is the prototype object. ECMA-262 says of its own prototype objects that they are no `Error` instances and have no [[ErrorData]] (§20.5.3, §20.5.6.3), so an exception's prototype is not like a built-in exception.

**What engines do.** Run on Dec 30 2026:

| | Chromium 159 | Firefox 162 | WebKit 27.2 |
|---|---|---|---|
| `Error.isError(new DOMException)` | *true* | *true* | *true* |
| `Error.isError(new QuotaExceededError)` | *true* | has no such interface | *true* |
| `Error.isError(DOMException.prototype)` | *false* | *false* | *false* |

**What the transcription does.** Step 5 asks whether the interface is `DOMException` or inherits from it, and adds both slots (`spec-data/webidl/2026-09/corrections.txt`, `slots-of-a-domexception`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it. The prototype has neither. What is in a [[Stack]] is said in [open-points.md](../open-points.md).

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).

# `AggregateError` is a JavaScript error object, and no simple exception

**Clause**: Web IDL (Review Draft of September 2026) §2.8 Exceptions.

**What the text says.** A simple exception is an `EvalError`, a `RangeError`, a `ReferenceError`, a `TypeError` or a `URIError`, and “These correspond to all of the JavaScript error objects (apart from `SyntaxError` and `Error`, which are deliberately omitted as they are reserved for use by the JavaScript parser and by authors, respectively).”

**The problem.** ECMA-262 has `AggregateError` too, since ES2021 (§20.5.7), and the list does not have it. The sentence was true when it was written.

**What engines do.** A program can't tell: no text creates an `AggregateError` through Web IDL. DOM's `Observable` and others that need one would have to say how.

**What the transcription does.** What the list says: `CreateASimpleException` takes one of the five types. A text that asks for another one gets the constructor of that name.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).

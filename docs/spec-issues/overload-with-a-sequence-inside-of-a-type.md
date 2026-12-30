# A sequence in a union, or one that can be null, breaks an assertion of overload resolution

**Clause**: Web IDL (Review Draft of September 2026) §3.6 Overload resolution algorithm, steps 12.8 to 12.11 and 14.

**What the text says.** Steps 12.8 and 12.10 choose an entry whose type at the index is “an async sequence type” or “a sequence type”, or

> • a nullable version of any of the above types • an annotated type whose inner type is one of the above types • a union type, nullable union type, or annotated union type that has one of the above types in its flattened member types

and set _method_. Step 14 then converts the argument with it:

> 14. If _i_ = _d_ and _method_ is not undefined, then
>     1. Let _V_ be _args_[_i_].
>     2. Let _T_ be the type at index _i_ in the type list of the remaining entry in _S_.
>     3. Assert: _T_ is a sequence type.
>     4. Append to _values_ the result of creating a sequence of type _T_ from _V_ and _method_.

**The problem.** For all of the bullets the assertion is false, and for an async sequence too. And step 4 gives “creating a sequence” the sequence type, which wants the type of its elements.

**What engines do.** `new WebSocket(url, ["chat"])` has the type `(DOMString or sequence<DOMString>)`, and works everywhere. It is not overloaded, so it does not come here; no overloaded operation in the texts that are pinned has such a type at its distinguishing index.

**What the transcription does.** Step 14 is for a type that is a sequence type or has one, and takes that one; an async sequence is converted by the steps after it, which ask for the method again (`spec-data/webidl/2026-09/corrections.txt`, `overload-with-a-sequence-inside-of-a-type`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).

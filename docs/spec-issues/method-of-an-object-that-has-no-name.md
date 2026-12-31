# A sequence that is read asynchronously asks an object that has no name

**Clause**: Web IDL (Review Draft of September 2026) §3.2.22 async_sequence<T>, steps 2 and 3.1.

**What the text says.** > 2. Let _method_ be ? GetMethod(obj, %Symbol.asyncIterator%).
>
> 3. If _method_ is undefined:
>    1. Set _syncMethod_ to ? GetMethod(obj, %Symbol.iterator%).

in the algorithm that converts “a JavaScript value _V_”.

**The problem.** No step says what _obj_ is, and _syncMethod_ is set without having been there. The other places that ask for these two methods (§3.2.24 Union types, steps 11.1.1.1 and 11.1.1.3) have GetMethod(_V_, …), and what these steps return has _V_ as its object.

**What engines do.** Firefox and WebKit have `ReadableStream.from`, which takes such a value (Streams §4.2.4): it asks the value that it is given for `Symbol.asyncIterator`, and then for `Symbol.iterator`. Chromium has no such function (Dec 31 2026).

**What the transcription does.** Both steps ask _V_, and the second one begins _syncMethod_ (`spec-data/webidl/2026-09/corrections.txt`, `method-of-an-object-that-has-no-name`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).

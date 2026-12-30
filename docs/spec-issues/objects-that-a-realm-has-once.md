# An interface object is made again wherever a property for it is defined

**Clause**: Web IDL (Review Draft of September 2026) §3.7.1 Interface object, step 11; §3.8.2, the global property references, step 3.1.2; §3.13.1 Namespace object, step 5.2.

**What the text says.** “Each realm must have its own unique set of each of the initial objects” (§3.1), among them the interface objects and the interface prototype objects. The steps that define the properties of the global object say

> 2. Let _interfaceObject_ be the result of creating an interface object for _interface_ with _id_ in _realm_.

and those of a namespace object the same. Step 11 of creating an interface object makes the prototype object, whose last steps want “the interface object of _interface_ in _realm_”.

**The problem.** Creating is no looking up. Read as written, `Text` on the global object is another function than the one that `Node.prototype` was made with, `Text.prototype.constructor` is a third one, and each of them makes the objects of the interfaces above it anew. No step says that a realm keeps what was made. In step 11 the interface object is not there yet for its own prototype.

**What engines do.** There is one of each: `Text.prototype.constructor === Text` and `Object.getPrototypeOf(Text) === CharacterData` are *true* in the three browsers.

**What the transcription does.** A realm keeps the two objects as soon as each is there, in step 11, and the two other places ask for the interface object of the realm, which makes it the first time (`spec-data/webidl/2026-09/corrections.txt`, `objects-that-a-realm-has-once`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).

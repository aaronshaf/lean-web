# A slot of a function is set before the function is made

**Clause**: Web IDL (Review Draft of September 2026) §3.7.1 Interface object, steps 7 and 10.

**What the text says.** > 7. Set _F_.[[Unforgeables]] to _unforgeables_.

and three steps later

> 10. Let _F_ be CreateBuiltinFunction(_steps_, _length_, _id_, « [[Unforgeables]] », _realm_, _constructorProto_).

**The problem.** Step 7 speaks of _F_, which only step 10 makes. Read as written, no interface object can be created.

**What engines do.** Every browser has interface objects, and what step 7 means is there in all of them: an object of an interface with an unforgeable member has it as a property of its own, such as `isTrusted` of an `Event`.

**What the transcription does.** Step 7 does nothing, and step 10 sets the slot right after it has made _F_ (`spec-data/webidl/2026-09/corrections.txt`, `function-that-is-not-there-yet`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).

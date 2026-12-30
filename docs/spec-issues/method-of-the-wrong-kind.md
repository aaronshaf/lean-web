# A union with an async sequence takes the wrong method

**Clause**: Web IDL (Review Draft of September 2026) §3.2.24 Union types, step 11.1.1.2.

**What the text says.** > 1. Let _asyncMethod_ be ? GetMethod(_V_, %Symbol.asyncIterator%).
> 2. If _asyncMethod_ is not undefined, return an IDL async sequence value with object set to _V_, method set to _syncMethod_, and type set to *"async"*.
> 3. Let _syncMethod_ be ? GetMethod(_V_, %Symbol.iterator%).

**The problem.** Step 2 uses _syncMethod_, which step 3 makes. It means _asyncMethod_, as the conversion to an async sequence alone has it (§3.2.22, step 4).

**What engines do.** No interface that a browser ships has a union with an async sequence today, so no page can tell.

**What the transcription does.** Step 2 has _asyncMethod_ in that place (`spec-data/webidl/2026-09/corrections.txt`, `method-of-the-wrong-kind`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).

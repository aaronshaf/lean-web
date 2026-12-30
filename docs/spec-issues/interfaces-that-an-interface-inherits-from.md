# The list of the interfaces that one inherits from never ends

**Clause**: Web IDL (Review Draft of September 2026) §2.2 Interfaces, the inclusive inherited interfaces of an interface, step 3.2.

**What the text says.** > 3. While _interface_ is not null:
>    1. Append _interface_ to _result_.
>    2. Set _interface_ to the interface that _I_ inherits from, if any, and null otherwise.

**The problem.** _I_ is the interface that the list is asked for, and no step changes it. For an interface that inherits from another, step 3.2 sets _interface_ to the same one each time, and the loop goes on for ever.

**What engines do.** Every browser goes up the chain: `document.body instanceof EventTarget` is *true*, through `HTMLElement`, `Element` and `Node`.

**What the transcription does.** Step 3.2 takes the interface that _interface_ inherits from (`spec-data/webidl/2026-09/corrections.txt`, `interfaces-that-an-interface-inherits-from`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).

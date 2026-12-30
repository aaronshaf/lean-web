# The name of a setter uses an identifier that is not there

**Clause**: Web IDL (Review Draft of September 2026) §3.7.6 Attributes, the attribute setter, step 5.

**What the text says.** > 5. Let _name_ be the string *"set "* prepended to _id_.

**The problem.** _id_ is set in the steps of the function that step 4 describes (“Let _id_ be _attribute_'s identifier”), and is not there outside of them. The same step for a getter has “_attribute_'s identifier”.

**A program.** ```js
console.log(Object.getOwnPropertyDescriptor(Element.prototype, "id").set.name);
```

**What engines do.** The three browsers log `set id`.

**What the transcription does.** The step has _attribute_'s identifier in the place of _id_ (`spec-data/webidl/2026-09/corrections.txt`, `identifier-of-another-function`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).

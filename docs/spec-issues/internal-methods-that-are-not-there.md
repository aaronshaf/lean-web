# An internal method that an object does not have

**Clause**: ES2026 §6.1.7.2 Object Internal Methods and Internal Slots.

**What the text says.**

> If, at runtime, the implementation of an algorithm attempts to use an internal method of an object that the object does not support, a *TypeError* exception is thrown.

**The problem.** No step relies on this. Only [[Call]] and [[Construct]] can be missing, since every object has the eleven of Table 4. One step of the text uses [[Call]], in the operation Call (§7.3.13), which asks IsCallable first and throws the *TypeError* itself. One uses [[Construct]], in the operation Construct, and its parameter is "a constructor". So the sentence would only speak where a step breaks what a header says, and then it would hide that.

**A program.** None is known that would show the difference.

**What the transcription does.** A run stops as stuck where a step uses an internal method that is not there, and names the step.

**What engines do.** There is nothing to compare.

**Known elsewhere.** Not looked for yet.

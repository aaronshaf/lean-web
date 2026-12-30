# Abstract Closures that return a return completion

**Clause**: ES2026 §6.2.8 The Abstract Closure Specification Type.

**What the text says.**

> If an Abstract Closure returns a Completion Record, that Completion Record must be either a normal completion or a throw completion.

**The problem.** Several closures return a return completion. Those of the iterators that `Iterator.concat` (§27.1.3.2.1) and `Iterator.prototype.map`, `filter`, `take`, `drop` and `flatMap` (§27.1.3.3) make end with "Return ReturnCompletion(*undefined*)". They are the steps of a Generator, and GeneratorStart (§27.5.3.1) takes that completion as the end of it, as it does with the body of a generator function.

**A program.** `[...[1, 2].values().map((x) => x)]` runs such a closure to its end.

**What the transcription does.** What the steps say: the closure returns the return completion, and the Generator is done with the value *undefined*.

**What engines do.** Nothing that a program can see depends on the kind of the completion.

**Known elsewhere.** Not looked for yet.

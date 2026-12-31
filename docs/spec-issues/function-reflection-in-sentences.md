# What a proposal changes in sentences

**Clause**: Legacy reflection features for functions of Feb 28 2020, “Additional component of execution contexts”, “Modification of the CreateUnmappedArgumentsObject abstract operation” and “Other adjustments”.

**What the text says.** It has the steps of the two getters and of one operation. What it changes in the edition it says in sentences: PrepareForOrdinaryCall gets a third parameter and one step more, its two callers pass it, every other algorithm that makes an ECMAScript code execution context sets the new component to *null*, CreateUnmappedArgumentsObject gets a second parameter and another last step but one, and CreateIntrinsics does not call AddRestrictedFunctionProperties any more.

**The problem.** None of these is a step that a generator reads, and the text was written for ES2019: there are module contexts by now that it does not know.

**A program.**

```js
function f(a) { return f.arguments; }
f(1, 2).length;
```

**What engines do.** `2`, in all three. Node 26.15.1, SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026.

**What the transcription does.** Each sentence is a correction of the step that it means, in the steps of today (`corrections.txt` of `legacy-function-reflection`, `function-reflection-in-sentences`), and `EcmaEngine.ProposalsTest` holds them against the sentences: `contexts_have_their_arguments`, `who_makes_unmapped_arguments`, `unmapped_arguments_say_their_callee`. The component is called Arguments there. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** This is the way the text is written, and no mistake.

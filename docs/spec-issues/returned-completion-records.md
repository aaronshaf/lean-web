# Completion Records that are returned without a word

**Clause**: ES2026 §14.12.4 Evaluation of a `switch` statement, step 9, and §13.15.5.2 DestructuringAssignmentEvaluation, three of its definitions for an |ArrayAssignmentPattern|; §5.2.4.3 Shorthands for Unwrapping Completion Records.

**What the text says.** In an operation that returns a Completion Record, a returned value goes through NormalCompletion first, unless the step says that it is a Completion Record already (§5.2.4.4). Then:

> It is an editorial error if a Completion Record is returned from such an abstract operation through any other means.

And, about its last example, `Return _completion_.` with a Completion Record in the alias:

> The following example would be an editorial error because a Completion Record is being returned without being annotated in that step.

**The problem.** The text does that itself in four places of its algorithms.

| Where | The steps |
|---|---|
| Evaluation of `SwitchStatement : switch ( Expression ) CaseBlock` (§14.12.4) | “Let _R_ be Completion(CaseBlockEvaluation of \|CaseBlock\| with argument _switchValue_).”, and in step 9 “Return _R_.” |
| DestructuringAssignmentEvaluation of `ArrayAssignmentPattern : [ Elision ]` (§13.15.5.2) | “Let _result_ be Completion(…).”, and in step 4 “Return _result_.” |
| the same of `[ Elision? AssignmentRestElement ]` | the same, in step 5 |
| the same of `[ AssignmentElementList ]` | the same, in step 4 |

By §5.2.4.4 as it is written, each of them would return a normal completion whose value is the Completion Record, and what a `switch` ends with, a `break` or an exception, would be lost. `Return ? _R_.` says what is meant, as §14.2.2 has it for a block.

The fifth place is the definition of `?` itself. In §5.2.4.3 a step with `?` stands for three steps, and the second one is “If _record_ is an abrupt completion, return _record_.”; its example has “return _tmp1_” in the same way. So no step with `?` would be allowed. §5.2.4.4 says of this expansion that “the result of applying Completion is returned directly in the abrupt case”, and there is no Completion in it.

**A program.**

```js
function f() { switch (1) { case 1: return "out of the switch"; } return "after it"; }
print(f());
```

**What the transcription does.** The steps are as they are, and NormalCompletion leaves a Completion Record alone where it comes in on its own (`Ecma.Machine.toCompletion`), so they do what is meant. The kernel looks for such steps in every algorithm: the four are the only ones (`EcmaEngine.CompletionTest.returned_completion_records`). `?` is an instruction of the machine and no shorthand, and it returns an abrupt completion as it is, which is what the three steps do (`EcmaEngine.AlgorithmConventionsTest.question_mark`).

**What engines do.** All three print `out of the switch`: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672@main were run.

**Known elsewhere.** We searched the issues and pull requests of tc39/ecma262 by keyword and found nothing about them. The draft of Dec 23 2026 has all five, the first one with another alias (_blockResult_).

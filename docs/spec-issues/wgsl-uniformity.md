# Values that WGSL's uniformity analysis loses

**Clause**: WGSL, the Candidate Recommendation Draft of Nov 28 2026, §15.2 Uniformity.

**What the text says.** §15.2.2 says of the analysis that it is “Sound, meaning that a uniformity failure will be triggered for a program that would break the uniformity requirements of builtins.”

**The problem.** Followed word by word, the rules of §15.2.3 to §15.2.8 let some such programs pass. In each of these places the text itself says elsewhere what is missing:

| | Place | What is lost | What the text says of it | What is read |
|---|---|---|---|---|
| 1 | §15.2.8, the rule for “`let`-declaration, or non-built-in formal parameter” | An input of an entry point that has a location: its node `param_i` leads nowhere, for nobody calls an entry point | §15.2: “These non-uniform values can often be traced back to certain sources that are not statically proven to be uniform.”, and “User-defined inputs” is one of them | the node is `MayBeNonUniform`, as for a built-in value that is not uniform |
| 2 | §15.2.7, the exceptions among the built-in functions | What the atomic functions return. They are no exceptions, so their result is uniform if the pointer to the memory is, though `atomicAdd` gives every invocation another number | §15.2.3 says of the tag that every parameter of theirs has: “If the parameter is a pointer, then the values stored in the memory pointed to by the pointer must also be uniform.” | their function tag is `ReturnValueMayBeNonUniform` |
| 3 | §15.2.7, `ParameterContentsRequiredToBeUniform.S` | What a pointer parameter points to when the function is called. The edge is from `RequiredToBeUniform.S` to `Vout(call)`, the value after the call, and a function that needs the old value can write a new one | §15.2.3: “The value stored in the memory pointed to by the pointer parameter must be a uniform value.” | an edge to the value before the call as well |
| 4 | §15.2.7, `ParameterReturnContentsRequiredToBeUniform` | The same for the value that a function returns: the edge is to `arg_i`, the node of the pointer | the sentence in the second row | an edge to the value before the call as well, where the return value depends on it |
| 5 | §15.2.7, “the reachable parameters recorded previously” | Nothing before records them | “add an edge from Vout(call) to each corresponding arg_i” | those whose nodes `Value_return_i_contents` reaches |
| 6 | §15.2.6, `e1 = e2` with an index on the left side | The index: the node `LV` leads to it, and the value of the variable after the statement is another node | the note beside it: “LV is the result value from the value analysis.” | the value of the variable has an edge to `LV` |
| 7 | §15.2.6, the end of a function without `return` | What the function leaves in the memory of its pointer parameters: only `return` has the edges from `Value_return_i_contents` | §11.2: “A user-defined function with no return type returns when it executes a return statement, or when execution reaches the end of its function body.” | the end of the body has them too, if control flow gets there |
| 8 | §15.2.7, the value `Vout(call)` of a variable after a call | Whether the call was there at all. A function that writes a literal through its pointer gives `Vout(call)` no edge, so after `if i > 0 { set(&x); }` the variable `x` is uniform | For `x = 1;` in the same place §15.2.6 has an edge from the variable to the literal, and §15.2.8 one from the literal to the control flow | an edge from `Vout(call)` to `CF`, where what the parameter points to after the call depends on the control flow in which the function begins |

**A module** for the third row, whose barrier only some invocations reach:

```wgsl
fn check(p: ptr<function, u32>) {
  if *p > 0 { workgroupBarrier(); }
  *p = 0;
}

@compute @workgroup_size(4)
fn main(@builtin(local_invocation_index) i: u32) {
  var x = i;
  check(&x);
}
```

**The other way round.** §15.2.7 gives `subgroupAll` and eleven more functions the function tag `NoRestriction` at the scope of a subgroup, where their results are the same for all invocations. It says nothing of their parameters, whose tag stays `ParameterReturnContentsRequiredToBeUniform`, so `if subgroupAll(x) { … }` is still not uniform where `x` is not. That is followed as it is written.

**What the transcription does.** The tables of rules are read as they are, and `Shaders.Wgsl.Uniformity` follows them with the readings above. `Shaders.Test.Wgsl.Uniformity` has a module for each row.

**What others do.** Asked for the eighth row alone: Chromium 159.0.8154.112 refuses such a module, as it is read here, and also one whose function writes nothing through its pointer, which is taken here. Firefox 162.0.2 takes both (`getCompilationInfo()` with WebGPU on SwiftShader, Dec 30 2026). WebKit's build for Linux has no WebGPU, and was not run. The browsers' answers for the other rows come with spec 067's profiles.

**In the conformance suite.** At commit 0042084b of gpuweb/cts, `src/webgpu/shader/validation/uniformity/uniformity.spec.ts` has the module of the eighth row, and expects an error.

**Known elsewhere.** Not searched yet.

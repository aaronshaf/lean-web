# Plan: the compiled spec (L1)

Not begun: L1 comes after the whole browser (spec 001 FR10). This says what two prototypes gave on Dec 30 2026, so that whoever builds it begins with that. Neither handles every program, nothing about them is proved, and neither is in the repository.

## What was tried

**1. One loop for all programs.** Each algorithm's code is read once into instructions of its own (the ones that `buildString` runs most got a form each, the others keep their expressions), and a loop goes from one to the next without a configuration for each step. The machine and the loop took the same number of steps in every run below. Where a run was stopped by its budget, the activations, the execution contexts and the store were compared too, and were equal; at the end of a run only the number of steps and the result were.

| Run | Steps | Machine | Loop | |
|---|---|---|---|---|
| `buildString(20000)` | 22,139,819 | 13,701 ms | 4,971 ms | 2.75 times |
| test262, `built-ins/Array/prototype/sort/stability-2048-elements` | 16,385,851 | 8,739 ms | 5,889 ms | 1.48 |
| the same, stopped after 7,000,001 steps, 482 activations deep | | 1,693 ms | 1,998 ms | 0.84 |
| test262, `built-ins/Math/round/S15.8.2.15_A6` | 17,297,975 | 13,134 ms | 6,684 ms | 1.96 |
| the same, stopped after 7,000,001 steps | | 5,082 ms | 2,441 ms | 2.08 |
| test262, `built-ins/TypedArray/prototype/copyWithin/negative-out-of-bounds-target` | 19,094,244 | 13,979 ms | 7,731 ms | 1.80 |
| the same, stopped after 7,000,001 steps | | 4,433 ms | 2,370 ms | 1.86 |

One measurement each, on a machine that did other work beside them; three more runs of `buildString` with the loop took 5,016 to 5,110 ms. Why the loop is slower for the first part of the sort is not known. The instructions with a form of their own were chosen from `buildString`, so its number is the best one to be had and not what a program can expect.

**2. Algorithms as Lean functions.** Six of them, written by hand: what evaluates an identifier (Evaluation of |IdentifierReference|, ResolveBinding, GetIdentifierReference, HasBinding) and what gives its value (GetValue, GetBindingValue). With the variable in the innermost environment or in one of up to ten around it, they took 11 to 16 times less than the machine, and came to the same number of steps and the same store. They have one way through each algorithm, that of a declarative environment. The others were left out.

## What it says

- **A loop is not enough.** With it a step takes 225 ns instead of 619 in `buildString`. The search for the next instruction, 17 % of a step of the machine, is gone, and so is the configuration that each step makes; what that one took was not measured apart. What is left, by a profile of the loop: expressions, conditions and primitives 20 %, the loop 16 %, the tree of the store 16 %, making and freeing objects 22 %, long names 11 %, the rest 15 %.
- **Functions are what brings a factor of ten or more, if generated ones are as good as those by hand.** That is not measured: nobody has written the generator, and six functions with one way through each say nothing about the size of the whole.
- **Only the functions are of use for proofs.** GetIdentifierReference is an ordinary recursive function there, about which one can state a theorem. In the loop no algorithm becomes a function.
- **A step that the loop leaves to the machine must not turn its activations into the machine's.** The first version did that for the steps of loops over Lists, and the sort above took 137 s with it instead of 8.7.

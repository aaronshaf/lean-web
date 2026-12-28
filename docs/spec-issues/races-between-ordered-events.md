# Two events that are in a race although one is before the other

**Clause**: ES2026 §29.8 Races, step 1.a.

**What the text says.** Two events of shared memory are in a race when they are not ordered, and one of them writes what the other reads or writes:

> 1. If _E_ and _D_ are not the same Shared Data Block event, then
> a. If it is not the case that both _E_ happens-before _D_ in _execution_ and _D_ happens-before _E_ in _execution_, then

**The problem.** happens-before is a strict partial order in every execution that the memory model allows (§29.7.5), so no two events are each before the other, and the condition is true of any two. Read as written, a write and a later read of the same byte in one agent are in a race, and every program that uses a SharedArrayBuffer has one. What the clause means is that neither is before the other.

**A program.**

```js
const array = new Int32Array(new SharedArrayBuffer(4));
array[0] = 1;
array[0];
```

By the text this program has a data race (§29.9).

**What the transcription does.** §29.8 is not in the generated steps: the machine looks for races itself, and takes the condition as it is meant, that neither event is before the other (specs/013-built-ins/plan.md).

**What engines do.** Nothing that a program can see depends on whether two events are in a race: the word only says for which programs the order of the steps explains everything (§29.10).

**Known elsewhere.** The pull request [tc39/ecma262#4021](https://github.com/tc39/ecma262/pull/4021), “Normative: exclude happens-before ordered events from races”, was closed without being merged. The draft of Dec 23 2026 has the same step. ecma-formal's list has it as [RacesNotBoth](https://drcarney66.github.io/ecma-formal/errata.html#RacesNotBoth).

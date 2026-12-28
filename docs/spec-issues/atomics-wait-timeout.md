# `Atomics.wait` when the time is up

**Clause**: ES2026 §25.4.3.14 DoWait ( _mode_, _typedArray_, _index_, _value_, _timeout_ ), the steps after AddWaiter; §25.4.3.11 SuspendThisAgent; §25.4.3.8 AddWaiter, step 2.

**What the text says.** A Waiter Record starts with *"ok"* in its [[Result]], and in the mode ~sync~ that is what DoWait returns:

> Let _waiterRecord_ be a new Waiter Record { […], [[Result]]: *"ok"* }.
> Perform AddWaiter(_WL_, _waiterRecord_).
> If _mode_ is ~sync~, then
> a. Perform SuspendThisAgent(_WL_, _waiterRecord_).
> […]
> If _mode_ is ~sync~, return _waiterRecord_.[[Result]].

**The problem.** The agent wakes either because of a notification or because the time is up, and no step tells the two apart. In the mode ~async~, a job sets [[Result]] to *"timed-out"* and takes the record out of the list; in the mode ~sync~ nothing does. So `Atomics.wait` returns *"ok"* after a timeout, although the clause of the function says that it returns “a String differentiating those cases”. The record also stays in the list. A second wait at the same place then stops at AddWaiter's assertion that there is no other record of this agent.

**A program.**

```js
const a = new Int32Array(new SharedArrayBuffer(4));
Atomics.wait(a, 0, 0, 10);
```

By the text this is `"ok"`.

**What the transcription does.** The transcription has the steps as they are. At the end of the generated SuspendThisAgent, after it is in the critical section again, a record that is still in the list means that nobody notified the agent: its [[Result]] becomes *"timed-out"*, and it is removed (`corrections.txt`, `atomics-wait-timeout`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists. That is what the job of the mode ~async~ does, EnqueueAtomicsWaitAsyncTimeoutJob, also when a notification comes at the same time.

**What engines do.** All three return `"timed-out"`, each time, and `Atomics.notify` finds no one waiting afterwards: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. test262 asks for it in `built-ins/Atomics/wait/false-for-timeout.js` and other tests.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of tc39/ecma262 on Dec 28 2026. The draft of Dec 23 2026 has the same steps. ecma-formal's list has it as [DoWaitSyncTimeout](https://drcarney66.github.io/ecma-formal/errata.html#DoWaitSyncTimeout).

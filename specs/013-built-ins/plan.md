# Plan: built-ins (M2)

Lane: ecma-builtins, whose work the notation, machine and parser agents share. Order of work; each task names the requirements it serves and the test that shows it.

1. **The transcription** (FR1, FR2, FR3, FR4): clauses 19 to 28 and Annex B's, by the notation agent. Shown by `gen --check` and by test262's directories, group by group.
2. **The primitives that they need** (FR1, FR2, FR4): by the machine agent, with the plans of specs 011 and 012. Shown by the kernel's tests of primitives and by the same directories.
3. **Shared memory** (FR6): `Ecma.Machine.Memory`, by the machine agent. Shown by `EcmaEngine.SharedTest`, where the kernel runs one agent and two, and by `suite test262/built-ins/SharedArrayBuffer`.
4. **Several agents** (FR6): `Host.Cluster`, critical sections and waiting, and `$262.agent`, by the parser agent (plan of spec 015, task 10). Shown by `suite test262/built-ins/Atomics`.
5. **Garbage collection as a choice** (FR5): not begun. Nothing is ever collected, and no FinalizationRegistry callback is queued.

## Decisions

- **A read of shared memory finds the last write of the run** (`Ecma.Machine.Memory`). "The memory model guarantees sequential consistency of all events for data race free programs" (§29.10), so the order of the steps is one valid execution, and the choice of the agent that takes the next step gives the others. A run stops with `unsupported: data race` where two of its events are in one (DEC-2).
- **Who is before whom is counted.** An agent counts how many events of each agent happen before what it does next, an event keeps that count, and a byte keeps the events that wrote it last. A read of a byte that another agent wrote, with both events ~seq-cst~ on the same range, takes over what the writer had seen; so does an agent that enters a critical section, and one that the host lets know. What the standard's Records have no field for is in fields that no step names.
- **An event is one thing for other agents.** Reading the bytes and adding the event are steps of their own in the text, and a read-modify-write calls its modification in between. The Agent Record says so with [[IsInEvent]], and a cluster lets no other agent take a step then.
- **§29.8 is read as it must be meant.** "If it is not the case that both _E_ happens-before _D_ in _execution_ and _D_ happens-before _E_ in _execution_" holds for any two events, because happens-before is a strict order. Two events are in a race when neither is before the other.

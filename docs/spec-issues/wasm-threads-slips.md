# Slips in the threads proposal

**Clause**: WebAssembly's proposal for threads and atomics at its commit of Jul 30 2026, by section and place there (its words are not repeated here): `document/core/exec/{relaxed,runtime,instructions,modules}.rst`, `document/core/appendix/properties.rst`, and the overview.

**The problem.** What is written cannot be meant:

- **Relaxed Memory Model, Preliminary Definitions, 1.** Two actions overlap when the *union* of their ranges is not empty, so everything overlaps with everything. The intersection is meant, as the rule about initial writes needs it (Consistency, 2).
- **Relaxed Memory Model, Traces, 3.** The rule puts the time of every *later* event before that of the first one. The words before it (2) say the order of reduction.
- **Relaxed Memory Model, Consistency, 4.** The last premise is about all the writes that a read takes something from, and its rule (7) is defined for one.
- **Allocation, Memories, 1 and 2.** The first action writes the length in *pages*, and every load and store compares it with an offset in *bytes*. The second one writes 64 zeros for a page, and leaves out the factor 1,024.
- **External Typing, memories, 7 and 9.** The type of a shared memory gets its length in *bytes* as its minimum, where limits are in pages.
- **`memory.grow`.** The words say that growing fails above the maximum of the memory's type. The rule for a shared memory has no such condition.
- **Atomic instructions.** For a read-modify-write the words push the computed value and the formula the one that was read; both formulas of the compare-exchange on a shared memory give a value that nothing defines. The value that was read is meant, as the overview has it.
- **`memory.atomic.waitN`.** The timeout is an `i64`, and is given its sign as a number of *N* bits. The instruction that waits then gets the number without its sign, so that it is never negative, and a wait would always time out.
- **`memory.atomic.notify`.** One letter is the length of the memory and the number of threads that were woken.
- **`v128.loadMxN` that traps.** The formula performs the read of the data too, behind the end of the memory. The words, and the formulas of the other loads, only read the length.
- **`atomic.fence`.** Its action has an ordering, which the grammar of actions does not have.
- **Soundness, Administrative Instructions.** The instruction that waits has no result in its typing rule, and leaves an `i32` in its steps. The instruction that stands for the host has no typing rule.
- **Binary and Text Format.** The document has no production for a shared memory: only the overview gives the flag `0x03`, and the word `shared` is only in its examples. Neither says what the flag of a shared memory with 64-bit addresses is.
- **The overview, Wait, 13.** Waiting traps when 2³² threads would wait at one place. The document has no such rule.
- **The overview, Shared Linear Memory, Instantiation, 8.** What an instance's data segments write is to happen before what another agent does with the memory once it has the instance. The document has no action that orders the two: the writes of a segment have no ordering, and handing something to another thread is the host's part.

**A module.** `memory.atomic.wait32` with the timeout -1 waits until it is woken, by the words, the overview and the suite (`wait_notify.wast`); by the rules as written it may end with 2.

**What the transcription does.** What is meant is in the core's source (`proposals.txt`: `proposal-shared-memories`, `proposal-atomic-instructions`, `proposal-shared-accesses`) and in `Wasm.Threads`: the length in bytes, a type in pages, growing within the maximum of the type, the value that was read, the timeout with the sign of 64 bits, and a wait that leaves an `i32`. A shared memory with 64-bit addresses has the flag `0x07`: the bits for a maximum, for sharing and for the address type, each as it is alone.

**What others do.** V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run on Dec 31 2026 and agree in all that a program can see:

- The last word of the first page can be read, and what stands behind it traps. A new page has zeros up to its end (Allocation).
- A memory with one page is no import for a type with at least two, and is one after it has grown (External Typing). Growing above the maximum gives -1, and up to it the old size.
- `i32.atomic.rmw.add` and `rmw.cmpxchg` give the value that was read.
- A wait with the timeout -1 still waits after 1.5 seconds and gives 0 when somebody wakes the thread; one of 300 ms gives 2; and one with another number at its place gives 1. `memory.atomic.notify` gives 0 where nobody waits.
- `v128.load8x8_s` traps behind the end and not at it, and `atomic.fence` runs.
- The flags `0x03` and `0x07` are taken; `0x02` and `0x06`, shared without a maximum, are refused. SpiderMonkey's reader of the text format makes `0x03` of `(memory 1 3 shared)` and `0x07` of `(memory i64 1 3 shared)`.

Nobody can see the other places: which actions overlap, the order of a trace, whether a read has several writes, the ordering of a fence, the two typing rules, a wait of 2³² threads, and what comes before what when an instance is handed over. They are in [open-points.md](../open-points.md#webassemblys-proposals), each with what the transcription takes.

**Known elsewhere.** Not searched yet.

# Slips in the memory model

**Clause**: ES2026 §29.6.2 reads-bytes-from, §29.6.5 synchronizes-with, §29.6.6 happens-before, §29.7.2 Coherent Reads.

**What the text says.** Three sentences ask for something that the chapter does not have, or leave out what they need:

> For events _E_ and _D_, _E_ synchronizes-with _D_ in _execution_ if _execution_.[[HostSynchronizesWith]] contains (_E_, _D_).

> SharedDataBlockEventSet(_execution_) contains both _E_ and _D_, _E_.[[Order]] is ~init~, and _E_ and _D_ have overlapping memory ranges.

> If there exists a WriteSharedMemory or ReadModifyWriteSharedMemory event _V_ that has _byteLocation_ in its memory range such that _W_ happens-before _V_ in _execution_ and _V_ happens-before _R_ in _execution_, then

**The problem.**

- **[[HostSynchronizesWith]]** is no field of a candidate execution: Table 94 has [[EventsRecords]] and [[ChosenValues]]. §29.6.4 calls the same thing "its host-synchronizes-with Relation", which the host provides.
- **"Overlapping"** leaves out equal ranges: "the ranges are not equal, and their intersection is non-empty" (§29.1). So an ~init~ event, which is one byte long, does not happen before an access to that one byte by this sentence. An `Int8Array` over a new SharedArrayBuffer reads bytes that nothing orders before the read.
- **"Has _byteLocation_ in its memory range"** does not ask for the block, and a memory range is a Set of integers without it (§29.1). Two blocks have the same indices, so a write to another block would count, and coherent reads would refuse executions that are right. §29.6.2 has the same words for the events that a read reads its bytes from.
- **"A candidate execution always admits a reads-bytes-from function"** (§29.6.2) is not so for every Record with those fields: a read of a byte that no event has written has none. It is so for the executions that a program makes, since a block begins with an ~init~ event for each of its bytes (`Ecma.MemoryModel.Execution.admits_readsBytesFrom`).

**A program.** None can show it: these sentences say which executions there are, and a run here is one of them.

**What the transcription does.** `Ecma.MemoryModel` has the relation that the host provides beside the two fields. The rule about ~init~ is there as it is written. A byte's place is its block and its index (`SharedDataBlockEvent.Touches`). In a run (`Ecma.Machine.Memory`) a byte that nobody wrote has its first value, and that is before everything else, whatever the size of the access.

**What engines do.** Nothing that a program can see depends on these three sentences.

**Known elsewhere.** Not looked for yet.

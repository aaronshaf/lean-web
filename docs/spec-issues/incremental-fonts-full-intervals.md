# A set of characters that begins again after a full interval

**Clause**: Incremental Font Transfer, Candidate Recommendation Draft of October 13 2026, §5.3.3, "Decoding sparse bit set treeData", step 11.

**What the text says.** A node of the tree without any children stands for all numbers of its interval:

> If all bits v1 through vB are 0, then insert all integers in the interval [start + bias, start + bias + B^(H - depth + 1)) into S. Go to step 5.

and step 5 is:

> Initialize S to an empty set.

**The problem.** By these words the set is emptied right after the interval was put into it, and everything that was found before is lost. A node of this kind could only ever be the last one, and then the set would be empty. Step 13, which ends the round of every other node, has "Go to step 8", which is meant here too: step 8 looks whether there are more nodes.

**A set.** The text's own third example is `0d 03 31`, "The set {0, 1, 2, ..., 17}" with a branching factor of 4: its first node on the second level is full, for 0 to 15, and the next one leads to 16 and 17. By the steps as they are written the result is {16, 17}.

**What the transcription does.** The text contradicts itself, and the example says what is meant ([open-points](../open-points.md#fonts)). `Fonts.Incremental.BitSet.levels` goes on with the next node, as in step 13. `Fonts.Incremental.Test.sets_of_the_text` has the example.

**What decoders do.** read-fonts 0.46.0 has all 18 numbers from 0 to 17 for `0d 03 31`, run on Dec 30 2026 with skrifa 0.49.0, which brings it.

**Known elsewhere.** It is corrected in the repository of the text: at df3eaea5 step 11 ends with "Go to step 8". The draft of October 13 2026 doesn't have that. The issues there were not looked at yet.

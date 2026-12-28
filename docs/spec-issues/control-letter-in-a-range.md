# A range that starts or ends with `\c` and a digit, in Annex B

**Clause**: ES2026 §B.1.2.3 Static Semantics: IsCharacterClass, for `ClassEscape :: c ClassControlLetter`; §B.1.2.1.

**What the text says.** In a class, Annex B reads `\c1` as one character: `c` can have a digit or `_` after it there, and §B.1.2.4 gives the CharacterValue of that. The early errors of a range ask for more:

> NonemptyClassRanges :: ClassAtom `-` ClassAtom ClassContents
> - It is a Syntax Error if IsCharacterClass of the first |ClassAtom| is *false*, IsCharacterClass of the second |ClassAtom| is *false*, and the CharacterValue of the first |ClassAtom| is strictly greater than the CharacterValue of the second |ClassAtom|.

**The problem.** IsCharacterClass has no definition for `ClassEscape :: c ClassControlLetter`, in §22.2.1.6 or in the annex. By the rule for productions without one, it is asked of |ClassControlLetter| then, which has none either.

**A program.**

```js
/[\c1-\c5]/.test("\x12")
```

**What the transcription does.** The transcription has the definitions of the text. Read as written, a run stops at the pattern. The generated program has *false* for the alternative, as for every other escape of one character (`corrections.txt`, `control-letter-in-a-range`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists.

**What engines do.** All three give *true* for the program: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. With the flag `u` they throw a *SyntaxError*, as the text says. We found no test262 test with such a range.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of tc39/ecma262 on Dec 28 2026. The draft of Dec 23 2026 has the same definitions. ecma-formal's list has it as [IsCharacterClassControlLetter](https://drcarney66.github.io/ecma-formal/errata.html#IsCharacterClassControlLetter).

# test262 has no test of `Error.captureStackTrace`

**Clause**: Error.captureStackTrace of Mar 26 2026, `sec-error.capturestacktrace`.

**What the text says.** Error has a function `captureStackTrace`.

**The problem.** The profile `test262` has the proposals that the pinned test262 has tests of (spec 010 FR10), and it has none of this one.

**A program.**

```js
typeof Error.captureStackTrace;
```

**What engines do.** All three have it.

**What the transcription does.** The transcription and the profiles of the engines have it, and a realm of the profile `test262` does not (`corrections.txt` of `error-capturestacktrace`, `no-tests-of-captured-stacks`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** This is no mistake of the text, which is at stage 2 of TC39.

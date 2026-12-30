# A percentage in the string of a matrix is an error, too

**Section**: Geometry Interfaces Module Level 1 (Candidate Recommendation Draft of December 4 2025) §6.2 parse a string into an abstract matrix, step 2.

**What the text says.** The result is failure if any transform function “has <length> values without absolute length units”. A box that a percentage would be of is not there.

**The problem.** `translate()` takes a <length-percentage>. A percentage is no <length> and has no unit, so read as written it stays, and nothing says what 10% of an abstract matrix are.

**A program.** On any page:

```js
for (const text of ["translate(10%)", "translate3d(0, 0, 10%)", "scale(50%)"]) try { console.log(new DOMMatrix(text).a); } catch (error) { console.log(error.name); }
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 log `SyntaxError`, `SyntaxError` and `0.5`. `translate3d` takes only a <length> for z, and the 50% of `scale` are a number. They were run on Dec 30 2026.

**What the transcription does.** Step 2 returns failure for a percentage that is to be of a length, as for a length without an absolute unit (`spec-data/geometry/20251204/corrections.txt`, `dommatrix-percentages`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The draft has the same words (read on Dec 30 2026). We found no issue about it.

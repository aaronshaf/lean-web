# `fromFloat64Array` asks for the length of another array

**Section**: Geometry Interfaces Module Level 1 (Candidate Recommendation Draft of December 4 2025), `fromFloat64Array(array64)` of `DOMMatrixReadOnly` and of `DOMMatrix`, step 2.

**What the text says.** The methods take _array64_, and step 2 of both begins

> If _array32_ has 16 elements

**The problem.** There is no _array32_ in these steps: the sentence is that of `fromFloat32Array`. Read as written, no array with 16 elements makes a matrix.

**A program.**

```js
console.log(String(DOMMatrix.fromFloat64Array(new Float64Array([1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 5, 6, 7, 1]))));
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `matrix3d(1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 5, 6, 7, 1)`. An array with five elements is a *TypeError* in both. They were run on Dec 29 2026.

**What the transcription does.** The generated step asks for the length of _array64_ (`spec-data/geometry/20251204/corrections.txt`, `matrix-from-float64-array`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Fixed in the draft after this version, by [w3c/csswg-drafts#14770](https://github.com/w3c/csswg-drafts/pull/14770) of Nov 20 2026.

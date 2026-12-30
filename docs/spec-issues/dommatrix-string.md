# The string of a 3D matrix has twelve of its sixteen numbers

**Section**: Geometry Interfaces Module Level 1 (Candidate Recommendation Draft of December 4 2025), the stringification behavior of `DOMMatrixReadOnly`, step 4.

**What the text says.** For a matrix that is not 2D, step 4 appends "matrix3d(" and then `m11` to `m24`, each with a comma behind it, and goes on with `m41` to `m44`.

**The problem.** `m31`, `m32`, `m33` and `m34` are left out. Under the step a note says that the string is a `matrix3d()` function of CSS, which has sixteen numbers, and the example has sixteen. Read as written, no 3D matrix can be read back from its own string.

**A program.**

```js
console.log(String(new DOMMatrix([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16])));
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `matrix3d(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)`. They were run on Dec 30 2026.

**What the transcription does.** The generated steps append the four numbers behind `m24` (`spec-data/geometry/20251204/corrections.txt`, `dommatrix-string`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Fixed in the [draft](https://drafts.csswg.org/geometry-1/) after this version, which has the four numbers (read on Dec 30 2026).

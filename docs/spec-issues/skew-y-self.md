# `skewYSelf` says once that it skews along x

**Section**: Geometry Interfaces Module Level 1 (Candidate Recommendation Draft of December 4 2025), `skewYSelf(sy)` of `DOMMatrix`, step 1.

**What the text says.** The step is

> Post-multiply a skewX transformation on the current matrix by the specified angle _sy_ in degrees. The 2D skewY matrix is described in CSS Transforms with _beta_ = _sy_ in degrees.

**The problem.** The first sentence names one matrix, and the second one describes another. For an angle of 45° the first has 1 in `c`, and the second in `b`.

**A program.**

```js
const m = new DOMMatrix().skewYSelf(45);
console.log(m.b.toFixed(3), m.c.toFixed(3));
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `1.000 0.000`, the matrix of skewY. They were run on Dec 30 2026.

**What the transcription does.** It reads the two sentences as one that asks for the matrix of skewY, `The2DSkewYMatrix(sy)`: that is the one that the text describes, by the angle that the step has, and the method has its name from it. There is no correction, since the words can be read so.

**Known elsewhere.** Fixed in the draft after this version, by [w3c/csswg-drafts#15095](https://github.com/w3c/csswg-drafts/pull/15095) of Dec 21 2026.

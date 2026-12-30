# `consolidate` multiplies the transforms of a list that it has emptied

**Section**: SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §8.14.2 Interface SVGTransformList, `consolidate()`, steps 3 and 5.

**What the text says.** Step 3 detaches and removes all elements in the list. Step 5 lets _matrix_ be the product of the matrices of “each `SVGTransform` in the list, in order”, beginning with an identity matrix.

**The problem.** In step 5 the list is empty, so _matrix_ is always the identity matrix, and the method takes away every transform of the element.

**A program.** On a page with `<svg><g transform="translate(10 20) scale(2)"></g></svg>`:

```js
const { matrix } = document.querySelector("g").transform.baseVal.consolidate();
console.log(matrix.a, matrix.b, matrix.c, matrix.d, matrix.e, matrix.f);
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `2 0 0 2 10 20`. They were run on Dec 30 2026. One thing they do in different ways: Firefox writes `matrix(2, 0, 0, 2, 10, 20)` into the attribute, as step 10 asks, and in Chromium it stays as it was.

**What the transcription does.** The generated steps multiply first and then empty the list (`spec-data/svg2/20261006/corrections.txt`, `svg-consolidate`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Reported and open, with the same change: [w3c/svgwg#1306](https://github.com/w3c/svgwg/pull/1306) of Dec 26 2026. The newest draft has the same steps (read on Dec 30 2026).

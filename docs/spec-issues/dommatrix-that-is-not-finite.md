# A translation keeps the elements that it doesn't change

**Section**: Geometry Interfaces Module Level 1 (Candidate Recommendation Draft of December 4 2025) §6.6 `translateSelf`, step 1, and `scaleSelf`, step 3.

**What the text says.** “Post-multiply a 3D translation transformation on the current matrix.” Two matrices are multiplied by their formula, in which each element is a sum of four products.

**The problem.** The elements are numbers of JavaScript, and can be infinite. In the product with a translation the first three columns are multiplied by 1 and 0 only, and infinity times 0 is NaN: a matrix whose `e` is infinite would lose its `a` and `c` by `translate(1, 0)`.

**A program.** On any page:

```js
const matrix = new DOMMatrix([1, 0, 0, 1, Infinity, 0]);
for (const { a, b, c, d, e, f } of [matrix.translate(1, 0), matrix.scale(2)]) console.log(a, b, c, d, e, f);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 log `1 0 0 1 Infinity 0` and `2 0 0 2 Infinity 0`. For 15 matrices with an element that is infinite, NaN or −0, each as a 2D and as a 3D matrix, `translate(-1, -2)`, `translate(0, 0, 3)` and `translate(1, 2, 3)` give in all three what a sum for the last column alone gives, and `translate(1, 0)` and `translate(0, 1)` do so for 14 of the 15. What the three do differently is in [docs/disagreements.md](../disagreements.md). They were run on Dec 30 2026.

**What the transcription does.** A translation computes the last column and leaves the others, and a scaling multiplies each of the first three columns by its factor (`spec-data/geometry/20251204/corrections.txt`, `dommatrix-that-is-not-finite`). For finite elements that is the same product. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The draft has the same words (read on Dec 30 2026). We found no issue about it.

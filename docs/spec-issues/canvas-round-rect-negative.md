# A rounded rectangle to the left has its radii on the other side

**Section**: HTML (Review Draft of July 2026) §4.12.5.1.6 `roundRect`, steps 11.5 and 12.

**What the text says.** A width can be negative, and the introduction of the method says what comes of it: “When _w_ is negative, the rounded rectangle is flipped horizontally, which means that the radius values that normally apply to the left corners are used on the right and vice versa.” The steps scale all radii by “the minimum value of the ratios _w_ / _top_, _h_ / _right_, _w_ / _bottom_, _h_ / _left_” if it is less than 1, and then go to the points (_x_ + _upperLeft_, _y_), (_x_ + _w_ − _upperRight_, _y_) and so on.

**The problem.** There are two:

- With a negative width the ratios _w_ / _top_ and _w_ / _bottom_ are negative, so all radii change their sign, those along the height too.
- From _x_ the top side goes to the left. The points of the arcs are at _x_ + _upperLeft_, which is to the right of _x_, and at _x_ + _w_ − _upperRight_, which is to the left of _x_ + _w_: both are outside of the rectangle.

**A program.** On a page with `<canvas width=100 height=60></canvas>`:

```js
const context = document.querySelector("canvas").getContext("2d");
const alpha = (x, y) => context.getImageData(x, y, 1, 1).data[3];
context.roundRect(90, 10, -80, 40, [20, 0, 0, 0]); context.fill();
console.log(alpha(50, 30), alpha(88, 12), alpha(12, 12), alpha(95, 30));
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 log `255 0 255 0`: the corner at (90, 10) is round, the one at (10, 10) is not, and nothing is drawn outside of the rectangle. The same holds for a negative height. They were run on Dec 30 2026.

**What the transcription does.** Step 11.5 takes the absolute values of _w_ and _h_, and behind step 11.6 the radii along a negative side change their sign (`spec-data/html/2026-07/corrections.txt`, `canvas-round-rect-negative`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The newest text has the same steps (read on Dec 30 2026). We found no issue about it.

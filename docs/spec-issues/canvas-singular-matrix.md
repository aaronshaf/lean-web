# A canvas whose matrix has no inverse draws nothing

**Section**: HTML (Review Draft of July 2026) §4.12.5.1.10, the last paragraph; §4.12.5.1.13 the is point in path and is point in stroke steps; §4.12.5.1.22 the drawing model.

**What the text says.** “If a radial gradient or repeated pattern is used when the transformation matrix is singular, then the resulting style must be transparent black […]. Linear gradients and solid colors always define all points even with singular transformation matrices.” The two questions about points treat them as “coordinates in the canvas coordinate space unaffected by the current transformation”.

**The problem.** The current default path is in the coordinates of the bitmap, so it stays what it was when the matrix changes, and filling it with a color would draw it. A linear gradient would need a line that is transformed by the matrix: `scale(1, 0)` keeps a line along x and gives one along y no length. The text doesn't say what the points beside such a line get. In all browsers nothing is drawn, whatever the style is, and no point is in a path.

**A program.** On a page with `<canvas width=60 height=60></canvas>`:

```js
const context = document.querySelector("canvas").getContext("2d");
const isEmpty = () => !context.getImageData(0, 0, 60, 60).data.some((value) => value);
context.rect(10, 10, 40, 30);
console.log(context.isPointInPath(20, 20));
context.scale(1, 0);
context.fill();
console.log(isEmpty(), context.isPointInPath(20, 20));
const gradient = context.createLinearGradient(0, 0, 60, 0); gradient.addColorStop(0, "red"); gradient.addColorStop(1, "blue");
context.fillStyle = gradient; context.fill();
console.log(isEmpty());
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 log `true`, `true false` and `true`. The same holds for `stroke`, `fillRect`, `strokeRect`, `drawImage`, `fillText` and `strokeText`, for shadows, and for `globalCompositeOperation = "copy"`, which leaves the bitmap as it was. They were run on Dec 30 2026.

**What the transcription does.** Painting a shape or an image does nothing when the current transformation matrix is singular, and the answer to both questions is false (`spec-data/html/2026-07/corrections.txt`, `canvas-singular-matrix`). What `clip()` does then stays as the text has it, for the browsers differ ([docs/disagreements.md](../disagreements.md)). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The newest text has the same words (read on Dec 30 2026). The Web Platform Tests have it for rectangles (`2d.transformation.scale.zero`), which have no area then. We found no issue about it.

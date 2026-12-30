# An ellipse without a major radius is a point instead of a line

**Section**: HTML (Review Draft of July 2026) §4.12.5.1.6 the determine the point on an ellipse steps.

**What the text says.** The point at an angle is found on the eccentric circle, “with a radius equal to the semi-major axis of _ellipse_”. From there a line goes perpendicular to the major axis, and the result is “the point on _chord_ that crosses _ellipse_'s circumference”.

**The problem.** `ellipse()` takes a radius of 0. With _radiusX_ 0 and _radiusY_ 10 the circle is a point, so the chord has no length, and every angle gives the center. The ellipse is a line from one side of the center to the other, and the angles are to go along it.

**A program.** On a page with `<canvas width=80 height=40></canvas>`:

```js
const context = document.querySelector("canvas").getContext("2d");
const alpha = (x, y) => context.getImageData(x, y, 1, 1).data[3];
context.lineWidth = 2; context.ellipse(20, 20, 0, 10, 0, 0, Math.PI / 2); context.lineTo(60, 30); context.stroke();
console.log(alpha(40, 30), alpha(40, 25));
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 log `255 0`: the arc ends at (20, 30), and the line goes from there to (60, 30). From the center it would go through (40, 25). They were run on Dec 30 2026.

**What the transcription does.** Where the major-axis radius is 0, the point is at the minor-axis radius times the sine of the angle, along the other axis (`spec-data/html/2026-07/corrections.txt`, `canvas-ellipse-without-a-radius`). That is what the steps give for every radius that is not 0, however small. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The newest text has the same steps (read on Dec 30 2026). We found no issue about it.

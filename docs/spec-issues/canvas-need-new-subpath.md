# A canvas path needs a new subpath only once

**Section**: HTML (Review Draft of July 2026) §4.12.5.1.6 Building paths, the need new subpath flag.

**What the text says.** A path has a need new subpath flag. “When a path is created, its need new subpath flag must be set.” To “ensure there is a subpath” for a coordinate, a user agent creates a new subpath with that point if the flag is set, “as if the `moveTo()` method had been called”, and unsets the flag. Nothing else in the standard sets, unsets or asks for it.

**The problem.** The flag says something else than whether the path has a subpath, in both directions:

- `moveTo`, `rect`, `roundRect`, `arc` and `ellipse` leave it as it is. `quadraticCurveTo`, `bezierCurveTo` and `arcTo` begin with “ensure there is a subpath for” their first control point. So after `moveTo(0, 5)` the first curve does not begin at (0, 5): it begins a new subpath at its own control point.
- `beginPath` empties the list of subpaths and leaves the flag as it is, too. After a path that began with `lineTo` or a curve the flag is unset, so the next path gets no subpath from any of the four methods: `lineTo` does nothing for ever, and a curve asks for the last point of a subpath that is not there.

**A program.** On a page with `<canvas width=60 height=20></canvas>`:

```js
const context = document.querySelector("canvas").getContext("2d");
context.lineWidth = 4;
context.moveTo(0, 5); context.quadraticCurveTo(20, 5, 40, 5); context.stroke();
console.log([10, 30].map((x) => context.getImageData(x, 5, 1, 1).data[3]).join());
context.beginPath();
context.quadraticCurveTo(20, 15, 40, 15); context.stroke();
console.log([10, 30].map((x) => context.getImageData(x, 15, 1, 1).data[3]).join());
```

And with a canvas of the same size:

```js
const context = document.querySelector("canvas").getContext("2d");
context.lineWidth = 4;
context.lineTo(0, 5); context.lineTo(40, 5); context.stroke();
context.beginPath();
context.lineTo(0, 15); context.lineTo(40, 15); context.stroke();
console.log([5, 15].map((y) => context.getImageData(20, y, 1, 1).data[3]).join());
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `255,255` and `0,255` for the first program: behind `moveTo` the curve begins at (0, 5), and in an empty path at its own control point. By the text the first line would be `0,255`. For the second program both log `255,255`, and by the text the second path would have no line. They were run on Dec 30 2026.

**What the transcription does.** In the generated steps of `lineTo`, `quadraticCurveTo`, `bezierCurveTo` and `arcTo`, a path without subpaths gets one with the point, and one that has some stays as it is (`spec-data/html/2026-07/corrections.txt`, `canvas-need-new-subpath`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** A change that does the same is open, [whatwg/html#13530](https://github.com/whatwg/html/pull/13530) of Dec 27 2026: it takes the flag away, and “ensure there is a subpath” asks whether the path has no subpaths. The newest text has the same sentences as the draft (read on Dec 30 2026).

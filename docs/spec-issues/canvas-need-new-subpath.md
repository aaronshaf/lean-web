# A canvas path needs a new subpath for ever

**Section**: HTML (Review Draft of July 2026) §4.12.5.1.6 Building paths, the need new subpath flag.

**What the text says.** A path has a need new subpath flag. “When a path is created, its need new subpath flag must be set.” To “ensure there is a subpath” for a coordinate, a user agent creates a new subpath with that point if the flag is set, “as if the `moveTo()` method had been called”, and unsets the flag. Nothing else in the standard sets, unsets or asks for it.

**The problem.** `moveTo`, `rect`, `roundRect`, `arc` and `lineTo` leave the flag as it is. `quadraticCurveTo`, `bezierCurveTo` and `arcTo` begin with “ensure there is a subpath for” their first control point. So after `moveTo(0, 5)` the first curve does not begin at (0, 5): it begins a new subpath at its own control point.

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

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `255,255` and `0,255`: behind `moveTo` the curve begins at (0, 5), and in an empty path at its own control point. By the text both would be `0,255`. The same holds for `bezierCurveTo` behind a `rect` and for `arcTo` behind a `moveTo`. They were run on Dec 30 2026.

**What the transcription does.** The generated steps of the three methods ensure that there is a subpath only where the path has none, as `lineTo` has it in its own words (`spec-data/html/2026-07/corrections.txt`, `canvas-need-new-subpath`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The newest text has the same sentences (read on Dec 30 2026). We found no issue about it.

# A path that was made from another one goes on from it

**Section**: HTML (Review Draft of July 2026) §4.12.5.1.7 `Path2D` objects, the `Path2D(path)` constructor, steps 5 and 7, and `addPath`, steps 6 and 8.

**What the text says.** The constructor adds the subpaths of SVG path data to the new object. Around that it says

> Let (_x_, _y_) be the last point in _svgPath_. […] Create a new subpath in _output_ with (_x_, _y_) as the only point in the subpath.

`addPath` ends with the same two steps.

**The problem.** There are two:

- Path data can be empty, and the standard says so itself in a note there: “The resulting path could be empty.” Then there is no last point.
- The new subpath cuts what comes next off from what was added. `closePath` then closes a subpath with one point, and the subpath of the path data stays open. A line or a curve that follows has no join with the last line. A path that is made from another `Path2D` object doesn't get such a subpath (step 3).

**A program.** On a page with `<canvas width=40 height=40></canvas>`:

```js
const context = document.querySelector("canvas").getContext("2d");
context.lineWidth = 4;
const alpha = (x, y) => context.getImageData(x, y, 1, 1).data[3];
const corner = "M5 5L35 5L35 35";
const other = new Path2D(); other.addPath(new Path2D(corner));
for (const path of [new Path2D(corner), other]) {
  context.clearRect(0, 0, 40, 40);
  path.closePath(); context.stroke(path);
  console.log(alpha(20, 20));
}
const empty = new Path2D(""); empty.lineTo(5, 38); empty.lineTo(35, 38);
context.clearRect(0, 0, 40, 40); context.stroke(empty);
console.log(alpha(2, 19), alpha(20, 38));
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `255`, `255` and `0 255`. In the first two lines `closePath` closes the corner, and (20, 20) is on the line that closes it: by the text it would be 0. In the third the path begins with the first `lineTo`, as in every empty path. They were run on Dec 30 2026.

**What the transcription does.** The generated steps leave the two steps out in both places (`spec-data/html/2026-07/corrections.txt`, `canvas-path-of-a-path`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The first half is reported and open: [whatwg/html#3429](https://github.com/whatwg/html/issues/3429) of Jan 30 2018 asks whether these steps should depend on _svgPath_ having subpaths. We found nothing about the second half. The newest text has the same steps (read on Dec 30 2026).

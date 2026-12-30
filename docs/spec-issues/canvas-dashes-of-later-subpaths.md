# Only the first subpath of a canvas gets dashes

**Section**: HTML (Review Draft of July 2026) §4.12.5.1.4 Line styles, “trace a path”, step 8.20.

**What the text says.** Step 8 runs its substeps “for each subpath _subpath_ in _path_”. Substep 8.20 is

> *Post-cut*: If _position_ is greater than _subpath width_, then jump to the step labeled *convert*.

Substep 8.10, for a dash that goes beyond the end, says it in another way: “end these substeps for this subpath and start them again for the next subpath; if there are no more subpaths, then jump to the step labeled *convert* instead”.

**The problem.** The step labeled *convert* is behind the loop. So the first subpath that ends in a gap ends the loop, and all subpaths behind it stay solid.

**A program.** On a page with `<canvas width=120 height=20></canvas>`:

```js
const context = document.querySelector("canvas").getContext("2d");
context.lineWidth = 4; context.setLineDash([10, 10]);
context.moveTo(0, 4); context.lineTo(35, 4);
context.moveTo(0, 14); context.lineTo(35, 14);
context.stroke();
const at = (x, y) => context.getImageData(x, y, 1, 1).data[3];
console.log([5, 15, 25].map((x) => at(x, 4)).join()); console.log([5, 15, 25].map((x) => at(x, 14)).join());
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `255,0,255` twice: the second line has the same dashes. They were run on Dec 30 2026.

**What the transcription does.** The generated step goes on with the next subpath (`spec-data/html/2026-07/corrections.txt`, `canvas-dashes-of-later-subpaths`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Reported and open, with the same change: [whatwg/html#13529](https://github.com/whatwg/html/pull/13529) of Dec 27 2026. The newest text has the same step (read on Dec 30 2026).

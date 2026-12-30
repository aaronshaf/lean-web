# A canvas with dashes of length 0 only is never drawn

**Section**: HTML (Review Draft of July 2026) §4.12.5.1.4 Line styles, “trace a path”, steps 6 to 8.

**What the text says.** `setLineDash(segments)` takes any list of numbers that are finite and not negative, so `[0, 0]` is one. Step 6 of “trace a path” passes by the dashes when the dash list is empty. Step 7 adds up its entries as _pattern width_. In step 8, substep 11 increments _position_ by an entry and substep 21 goes back to it until _position_ is beyond the end of the subpath.

**The problem.** When all entries are 0, _position_ stays where it is and the substeps never end. With an offset below 0 the loop “while _offset_ is less than zero, increment it by _pattern width_” does not end either.

**A program.** On a page with `<canvas width=60 height=20></canvas>`:

```js
const context = document.querySelector("canvas").getContext("2d");
context.lineWidth = 4; context.setLineDash([0, 0]);
context.moveTo(0, 10); context.lineTo(40, 10); context.stroke();
console.log(context.getLineDash().join(), [5, 15, 25, 35].map((x) => context.getImageData(x, 10, 1, 1).data[3]).join());
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `0,0 255,255,255,255`: the line is solid. They were run on Dec 30 2026.

**What the transcription does.** Step 6 passes by the dashes also when the list has zeros only (`spec-data/html/2026-07/corrections.txt`, `canvas-dashes-of-zero`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Reported and open, with the same change: [whatwg/html#13529](https://github.com/whatwg/html/pull/13529) of Dec 27 2026. The newest text has the same steps (read on Dec 30 2026).

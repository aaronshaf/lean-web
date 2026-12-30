# Text without room gives less than its callers take

**Section**: HTML (Review Draft of July 2026) §4.12.5.1.5 Text styles, the text preparation algorithm, step 1.

**What the text says.** The algorithm returns three things: “an array of glyph shapes, […], a _physicalAlignment_ […], and an inline box”. Its first step is

> If _maxWidth_ was provided but is less than or equal to zero or equal to NaN, then return an empty array.

**The problem.** Here it returns one thing where all callers are told that there are three. `fillText` and `strokeText` only use the first, so what is meant is clear: there is nothing to draw.

**A program.** On a page with `<canvas width=60 height=20></canvas>`:

```js
const context = document.querySelector("canvas").getContext("2d");
context.font = "16px sans-serif";
context.fillText("MMM", 0, 16, 0);
console.log(context.getImageData(0, 0, 60, 20).data.some((value) => value));
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `false`: nothing is drawn, and nothing is thrown. A width of -5 and `strokeText` give the same. They were run on Dec 30 2026.

**What the transcription does.** The generated step returns an empty array, left as the alignment, and no box (`spec-data/html/2026-07/corrections.txt`, `canvas-text-without-width`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it. No program can see the last two.

**Known elsewhere.** The newest text has the same step (read on Dec 30 2026). We found no issue about it.

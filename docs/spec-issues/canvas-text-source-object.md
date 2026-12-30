# The text of a canvas asks an object that is not there for its language and direction

**Section**: HTML (Review Draft of July 2026) §4.12.5.1.5 Text styles, the text preparation algorithm, steps 5.1 and 7.3.1.

**What the text says.** The algorithm takes a string _text_, a `CanvasTextDrawingStyles` object _target_ and an optional length _maxWidth_. Where the language or the direction is *"inherit"*, it goes on with

> Let _sourceObject_ be _object_'s font style source object.

**The problem.** Nothing in the algorithm is called _object_. The context whose text is drawn is _target_.

**A program.** On a page with `<canvas width=60 height=20 style="direction: rtl">`:

```js
const canvas = document.querySelector("canvas"), context = canvas.getContext("2d");
context.font = "10px sans-serif";
context.fillText("abc", 30, 14);
const { data } = context.getImageData(0, 0, 60, 20);
console.log(data.some((value, i) => i % 4 === 3 && value > 0 && (i >> 2) % 60 < 28));
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `true`: the canvas is from right to left, so the text is in front of 30. With `context.direction = "ltr"` both log `false`. They were run on Dec 29 2026.

**What the transcription does.** Both generated steps ask _target_ (`spec-data/html/2026-07/corrections.txt`, `canvas-text-source-object`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The newest text of the standard says “_target_'s font style source object” in both places (read on Dec 29 2026).

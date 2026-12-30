# `getImageData` with a negative width makes an image with a negative width

**Section**: HTML (Review Draft of July 2026) §4.12.5.1.16 Pixel manipulation, `getImageData`, step 4.

**What the text says.** A rectangle can have a negative width or height: only zero is refused, in step 1. Step 4 is

> Initialize _imageData_ given _sw_, _sh_, _settings_, and defaultColorSpace set to this's color space.

“Initialize an `ImageData` object” takes “a positive integer number of pixels per row” and “a positive integer number of rows”.

**The problem.** With a negative _sw_ or _sh_ it is given something else than it takes. `createImageData`, right above, passes on the absolute magnitude of both.

**A program.** On a page with `<canvas width=20 height=20></canvas>`:

```js
const context = document.querySelector("canvas").getContext("2d");
context.fillRect(5, 6, 1, 1);
const image = context.getImageData(10, 10, -5, -4);
console.log(image.width, image.height, image.data[3]);
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `5 4 255`: the image is as large as the rectangle, and its first pixel is the one at (5, 6), the corner at the top left. They were run on Dec 30 2026. web-platform-tests asks for the same (`2d.imageData.get.source.negative`).

**What the transcription does.** The generated step passes on the absolute magnitudes (`spec-data/html/2026-07/corrections.txt`, `canvas-get-image-data-negative`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it. The source rectangle keeps its corners, as the text has them.

**Known elsewhere.** Fixed in the standard, by [whatwg/html#13124](https://github.com/whatwg/html/pull/13124), merged on Dec 14 2026. The newest text moves the corner and takes the absolute magnitude before it makes the image (read on Dec 30 2026).

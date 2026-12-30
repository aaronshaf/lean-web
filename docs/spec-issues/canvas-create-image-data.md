# `createImageData(imageData)` asks the context for a color space that it does not have

**Section**: HTML (Review Draft of July 2026) §4.12.5.1.16 Pixel manipulation, the method steps of `createImageData(imageData)`, step 2.

**What the text says.**

> Let _settings_ be the `ImageDataSettings` object «[ "`colorSpace`" → this's `colorSpace`, "`pixelFormat`" → this's `pixelFormat` ]».

Its introduction says that the method “returns an `ImageData` object with the same dimensions and color space as the argument”.

**The problem.** “This” is the context, and a `CanvasRenderingContext2D` has no attribute `colorSpace` or `pixelFormat`. Those are attributes of `ImageData`, and the one that is meant is _imageData_.

**A program.** On a page with `<canvas></canvas>`:

```js
const context = document.querySelector("canvas").getContext("2d");
const wide = new ImageData(2, 1, { colorSpace: "display-p3" });
console.log(wide.colorSpace, context.createImageData(wide).colorSpace, context.getContextAttributes().colorSpace);
```

**What browsers do.** Chromium 159.0.8154.112 logs `display-p3 display-p3 srgb`: the new object has the color space of the argument, and not that of the canvas. Firefox 162.0.2 logs `undefined undefined srgb`, for it has no color spaces in `ImageData`. They were run on Dec 30 2026.

**What the transcription does.** The generated step asks _imageData_ for both (`spec-data/html/2026-07/corrections.txt`, `canvas-create-image-data`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Fixed in the standard, by [whatwg/html#13123](https://github.com/whatwg/html/pull/13123) of Oct 25 2026: it says “_imageData_'s” in both places now (read on Dec 30 2026).

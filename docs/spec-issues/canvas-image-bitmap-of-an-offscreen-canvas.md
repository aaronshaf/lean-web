# `createImageBitmap` never answers for an `OffscreenCanvas`

**Section**: HTML (Review Draft of July 2026) §8.11 Images, `createImageBitmap`, step 6.

**What the text says.** Its argument is an `ImageBitmapSource`, and an `OffscreenCanvas` is one. Step 6 switches on _image_ and has a case for `img` and SVG `image`, `video`, `canvas`, a `Blob`, an `ImageData`, an `ImageBitmap` and a `VideoFrame`.

**The problem.** An `OffscreenCanvas` has no case, so nothing ever resolves the promise that step 7 returns.

**A program.**

```js
const canvas = new OffscreenCanvas(3, 2);
canvas.getContext("2d").fillRect(0, 0, 3, 2);
createImageBitmap(canvas).then((image) => console.log(image.width, image.height));
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `3 2`. They were run on Dec 30 2026.

**What the transcription does.** The generated case for a `canvas` element is that for an `OffscreenCanvas`, too: a copy of its bitmap, with the same origin-clean flag (`spec-data/html/2026-07/corrections.txt`, `canvas-image-bitmap-of-an-offscreen-canvas`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Reported and open since Jan 12 2018, [whatwg/html#3342](https://github.com/whatwg/html/issues/3342), with a change that does the same, [whatwg/html#13528](https://github.com/whatwg/html/pull/13528) of Dec 27 2026.

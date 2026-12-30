# A context draws on the bitmap that its canvas gave away

**Section**: HTML (Review Draft of July 2026) §4.12.5.3 The `OffscreenCanvas` interface, `transferToImageBitmap`, steps 3 and 4.

**What the text says.** The new `ImageBitmap` “references the same underlying bitmap data as this `OffscreenCanvas` object's bitmap”. Then

> Set this `OffscreenCanvas` object's bitmap to reference a newly created bitmap of the same dimensions and color space as the previous bitmap […]

**The problem.** A 2D context draws on its output bitmap. That is the same bitmap as its canvas has when the context is made, “so that they are shared” (the offscreen 2D context creation algorithm, step 6). Step 4 gives a new bitmap to the canvas alone, so the context keeps the one that was given away. By the text it draws into the image from then on, and the canvas stays empty.

**A program.**

```js
const canvas = new OffscreenCanvas(4, 4);
const context = canvas.getContext("2d");
context.fillStyle = "red"; context.fillRect(0, 0, 4, 4);
const image = canvas.transferToImageBitmap();
context.fillStyle = "blue"; context.fillRect(0, 0, 4, 4);
for (const source of [image, canvas]) {
  const other = new OffscreenCanvas(4, 4).getContext("2d");
  other.drawImage(source, 0, 0);
  console.log(other.getImageData(0, 0, 1, 1).data.join());
}
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `255,0,0,255` and `0,0,255,255`: the image stays red, and the canvas is blue. By the text the image would be blue and the canvas transparent. They were run on Dec 30 2026.

**What the transcription does.** In the generated steps a 2D context gets the new bitmap, too (`spec-data/html/2026-07/corrections.txt`, `canvas-transfer-keeps-the-context`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The newest text has the same steps (read on Dec 30 2026). We found no issue about it.

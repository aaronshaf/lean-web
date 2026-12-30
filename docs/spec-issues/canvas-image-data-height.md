# An `ImageData` without a given height has none

**Section**: HTML (Review Draft of July 2026) §8.11.1 The `ImageData` interface, the `ImageData(data, sw, sh, settings)` constructor, step 8.

**What the text says.** Step 6 computes the height from the data: “Let _height_ be _length_ divided by _sw_.” Step 8 is

> Initialize this given _sw_, _sh_, _settings_, and source set to _data_.

**The problem.** _sh_ is optional. Without it, step 8 passes on something that was not given, and nothing uses _height_ any more.

**A program.**

```js
const image = new ImageData(new Uint8ClampedArray(16), 2);
console.log(image.width, image.height);
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `2 2`: the height is the one that step 6 computes. They were run on Dec 30 2026.

**What the transcription does.** The generated step passes _height_ on (`spec-data/html/2026-07/corrections.txt`, `canvas-image-data-height`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Fixed in the standard, by [whatwg/html#13122](https://github.com/whatwg/html/pull/13122), merged on Dec 14 2026: it says “Initialize this given _sw_, _height_, …” now (read on Dec 30 2026).

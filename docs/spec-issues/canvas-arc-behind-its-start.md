# An arc from 2π to 0 is a circle in every browser, and next to nothing by the text

**Section**: HTML (Review Draft of July 2026) §4.12.5.1.6 the ellipse method steps, step 4.

**What the text says.** When _counterclockwise_ is false and _endAngle_ − _startAngle_ is at least 2π, the arc is the whole ellipse. Otherwise it is “the path along the circumference of this ellipse from the start point to the end point”, and it “can never cover an angle greater than 2π radians”.

**The problem.** `arc(x, y, r, 2 * Math.PI, 0)` draws a circle in every browser, and so does `arc(x, y, r, 0, 2 * Math.PI, true)`. By the text the arc goes on from the start point to the end point, and these two are the same point, but for the difference between `2 * Math.PI` and 2π. The double is smaller by 2.4 · 10⁻¹⁶, so the arc covers just that. If `Math.PI` were a little larger than π it would be the whole circle. So a program that draws circles gets nothing, and what an arc covers depends on the last bit of its angles.

**A program.** On a page with `<canvas width=80 height=80></canvas>`:

```js
const context = document.querySelector("canvas").getContext("2d");
const middle = (from, to) => {
  context.clearRect(0, 0, 80, 80); context.beginPath(); context.arc(40, 40, 30, from, to); context.fill();
  return context.getImageData(40, 40, 1, 1).data[3];
};
console.log(middle(2 * Math.PI, 0), middle(-Math.PI, -3 * Math.PI), middle(0.1, 0.1 - 2 * Math.PI), middle(0, 0));
```

By the text it is `0 0 255 0`: `0.1 - 2 * Math.PI` is rounded to a double that is 1.2 · 10⁻¹⁶ less than a turn behind 0.1.

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 log `255 0 0 0`. All three take the angles, their difference and 2π in single precision. When the end is behind the start by a whole number of turns there, they draw the whole circle, and otherwise what is left of a turn. 2π is 6.2831854820251465 in single precision, a little more than 2π, so `-Math.PI` to `-3 * Math.PI`, whose difference is 6.283185005187988, is just short of a turn. Of 800 arcs between angles such as −4π, −1, 0, 0.1, π and 1 + 2π, which we ran on Dec 30 2026, 798 are the same in all three.

**What the transcription does.** An arc whose end is behind its start gets its end ahead of the start, by what is left of a turn. The exact numbers say how far that is, but where they give nearly nothing and single precision nearly a turn, or the other way round, single precision counts (`spec-data/html/2026-07/corrections.txt`, `canvas-arc-behind-its-start`, and `TheEndAngleAheadOfTheStart` in `canvas-paths.notation`). That gives all 798. The two others, and three more very near to the start, are in [disagreements.md](../disagreements.md#htmls-canvas). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The newest text has the same steps (read on Dec 30 2026). [public-html, Apr 27 2008](https://lists.w3.org/Archives/Public/public-html/2008Jun/0190.html) has the same question, with the answer that both ways around from 0 to `2 * Math.PI` should be circles, and the text changed for one of them. Chromium's source says of this case that the text “does not indicate clearly” what happens, and that many pages draw their circles so.

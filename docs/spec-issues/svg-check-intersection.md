# `checkIntersection` asks whether another method was called

**Section**: SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §5.13.2 Interface SVGSVGElement, the steps of `checkIntersection` and `checkEnclosure`, step 1.

**What the text says.** “When checkIntersection(_element_, _rect_) or checkEnclosure(_element_, _rect_) is called”, step 1 makes a list “depending on what method we are in”, with the cases `getIntersectionList` and `getEnclosureList`.

**The problem.** The cases are those of the two methods before. In `checkIntersection` and `checkEnclosure` neither is true, the list stays empty, and both methods return *false* for every element that has something to draw.

**A program.** On a page with `<svg width=400 height=200><rect x=300 y=100 width=20 height=20 /></svg>`:

```js
const svg = document.querySelector("svg"), rect = document.querySelector("rect"), area = svg.createSVGRect();
Object.assign(area, { x: 290, y: 90, width: 40, height: 40 });
console.log(svg.checkIntersection(rect, area), svg.checkEnclosure(rect, area));
Object.assign(area, { x: 305, y: 105, width: 5, height: 5 });
console.log(svg.checkIntersection(rect, area), svg.checkEnclosure(rect, area));
```

**What browsers do.** Chromium 159.0.8154.112 logs `true true` and `true false`. Firefox 162.0.2 has neither method. They were run on Dec 29 2026.

**What the transcription does.** The two cases are `checkIntersection`, for the intersecting descendants, and `checkEnclosure`, for the enclosed ones (`spec-data/svg2/20261006/corrections.txt`, `svg-check-intersection`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The newest draft has the same steps (read on Dec 29 2026). We found no issue about it.

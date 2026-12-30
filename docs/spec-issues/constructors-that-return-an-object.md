# What a constructor's steps return is dropped

**Section**: Geometry Interfaces Module Level 1 (Candidate Recommendation Draft of December 4 2025) §2, §3, §5 and §6.3, the constructors of `DOMPoint`, `DOMPointReadOnly`, `DOMRect`, `DOMRectReadOnly`, `DOMQuad`, `DOMMatrix` and `DOMMatrixReadOnly`; HTML (Review Draft of July 2026) §4.12.5.1.7, that of `Path2D`; Web IDL §2.5.4 and §3.7.1.

**What the text says.** The constructor steps of these interfaces make an object of their own and return it: “Let _point_ be a new `DOMPoint` object. […] Return _point_.” For `Path2D` it is “Let _output_ be a new `Path2D` object. […] Return _output_.”

**The problem.** Web IDL has made an object already when the steps begin, with the prototype of the class that was called: “The constructor steps must do nothing, initialize the value passed as this, or throw an exception.” What they return is dropped. So `new DOMPoint(3)` would give the object as it was made, whose `x` is 0.

**A program.** On any page:

```js
class Point extends DOMPoint {}
console.log(new DOMPoint(3).x, new Point(4).x, new DOMRect(5).x, new DOMMatrix([7, 0, 0, 1, 0, 0]).a, new Point(4) instanceof Point);
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 log `3 4 5 7 true`. They were run on Dec 30 2026.

**What the transcription does.** The object that the steps change is _this_ (`constructors-that-return-an-object` in the `corrections.txt` of both texts). For a matrix, whose steps call others that make one, its values go into _this_. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The drafts of both texts have the same steps (read on Dec 30 2026). We found no issue about it.

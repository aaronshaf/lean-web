# Names in the layout of SVG's text that are of other steps

**Section**: SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §11.5 Text layout – Algorithm. The numbers are those of its list.

**What the text says, and the problem.** Nine steps name something that is not there or that belongs to another step.

| Step | The text | What is there |
|---|---|---|
| 3.2.1.6.1.1 | “If _i_ < _new_check_count_” | step 3.2.1.3 makes _new_chunk_count_ |
| 3.2.1.6.1.3, 3.2.1.6.1.5 | on a path, “unset _resolve_x_[_index_]”, or _resolve_y_ | the entry of this character is at _index_ + _j_; read as written, only the first one's is taken back, again and again |
| 3.2.1.6.1.6 | “set _resolve_dx_[_index_ + _j_] to _dy_[_i_]” | the condition is about _dx_ |
| 3.2.1.6.1.8 | past the end of `rotate`, “set _result_[_index_ + _j_] to _result_[_index_ + _j_ − 1]” | that is all of the character before, its flags included; `rotate` itself says that “the rotation value specified by the last number must be used” (§11.2.1) |
| 6.2 | “Set _index_ = 1.” | the first character is at 0, as in step 8.1: read as written, its `x` and `y` do nothing |
| 8.5.1, 8.5.2 | “If the character at index _i_ is …” | the loop goes over _index_ |
| 8.5.1.2.5 | the advance of “character _k_” | the same |

**A program.** On a page with this picture:

```html
<svg width=400 height=300>
  <text x="10 30 50" dx="0 3 5" dy="0 1 2" y=20>abcdef</text>
  <text x=10 y=60 rotate="10 20">abcd</text>
  <path id=p d="M10,100 h300" fill=none /><text><textPath href=#p><tspan y="50 60 70">abc</tspan></textPath></text>
</svg>
```

```js
const [shifted, turned, along] = document.querySelectorAll("text");
const at = (text, i) => { const { x, y } = text.getStartPositionOfChar(i); return `${x},${y}`; };
console.log(at(shifted, 0), at(shifted, 1), at(shifted, 2));
console.log([0, 1, 2, 3].map((i) => turned.getRotationOfChar(i)).join(" "));
console.log(at(along, 0), at(along, 1).split(",")[1], at(along, 2).split(",")[1]);
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `10,20 33,21 55,23` and `10 20 20 20`. For the text on a path Chromium logs `10,100 100 100`: it ignores `y` for each character, as the note at step 3.2.1.6.1.5 says. Firefox adds it, `10,150 160 170`, which no reading of the text does. They were run on Dec 29 2026.

**What the transcription does.** The generated steps have the names in the last column (`spec-data/svg2/20261006/corrections.txt`, `svg-text-layout`); [DIFFERENCES.md](../../DIFFERENCES.md) lists them. The transcription has the text's own words: _resolved_x_ and `CSS_positions`, for _resolve_x_ and _CSS_positions_, are read as the same name.

**What is still open.** With these names the steps place 48 of 150 random texts where both browsers place them, by a program of ours that does the steps. What keeps the others apart is no name but what a step does, and none of it is corrected yet:

| Step | What it does | What both browsers do |
|---|---|---|
| 3.2.1.6.1.1 | takes the flag “anchored chunk” away again where an element inside has no `x` and `y`, and the flag of step 2.3 where nothing has any: `<text text-anchor="middle">abc</text>` is not centered | center it |
| 3.2.1.6.1.8 | past the end of `rotate`, takes the angle of the character before, which a collapsed space does not have | take the last number of `rotate` |
| 3.2.1.6.1.5, 8.5.1.2.6 | for text on a path, keep the `y` of the `text` element, and the place where the text before the path ends | begin at the start of the path, unless `x` says where |
| 5.2.2.4.4 | divides by 0 where a `textLength` is about a single character | leave it where it is |
| 6.3.1, 6.3.2 | take the `dx` and `dy` of a character away where it has an `x` or `y` | add both |
| 8.5.1.2.11 | adds the angle of the path to a “rotate” that is still unspecified | add it to 0 |

**Known elsewhere.** The newest draft has the same steps (read on Dec 29 2026). [w3c/svgwg#617](https://github.com/w3c/svgwg/issues/617) is about names in step 4, [#839](https://github.com/w3c/svgwg/issues/839) about the flag “anchored chunk”, and [#1304](https://github.com/w3c/svgwg/pull/1304) proposes to keep the positions and rotations of each character; all three are open.

# The last span that an incremental font can show

**Clause**: Incremental Font Transfer, Candidate Recommendation Draft of October 13 2026, §4.6, "Determining what Content a Font can Render", the program with `supported_spans`.

**What the text says.** The program is to return "a list of spans, [start, end] inclusive, within shaping_unit that are supported by and can be safely rendered with ift_font". It goes through a shaping unit, makes the span longer as long as the font can show it, and adds it to the list when a character comes that it can't show:

> if current_end > current_start: supported_spans.append(Span(current_start, current_end - 1))

**The problem.** Behind the loop there is only "return supported_spans". A span that goes on to the last character of the unit is never added, since no character comes that would end it. By the sentence below the program, "any text from the shaping unit which is not covered by one of the returned spans is not supported by the incremental font and should be rendered with a fallback font", so text that the font has is shown in another font.

**A unit.** For a font that has A and B and not C:

| Unit | Spans of the program | Spans that the font can show |
|---|---|---|
| `AB` | none | 0 to 1 |
| `ACB` | 0 to 0 | 0 to 0, and 2 to 2 |

Before the program is used the whole unit has failed the same check, so a unit such as `AB` can't come to it. `ACB` can.

**What the transcription does.** The program contradicts the sentences around it, and these say what is meant ([open-points](../open-points.md#fonts)). `Fonts.Incremental.supportedSpans` adds the span that is open at the end. `Fonts.Incremental.Test.what_can_be_shown` has a unit that ends in one.

**What clients do.** The program is no part of the algorithm that clients follow: it "demonstrates a possible method", which a client may use. A search for its names finds nothing in fontations' crate for incremental fonts at 47a30161, nor in `ift-encoder` at 46bc01c4.

**Known elsewhere.** It is corrected in the repository of the text: at df3eaea5 the program adds the span that is open behind its loop. The draft of October 13 2026 doesn't have that. The issues there were not looked at yet.

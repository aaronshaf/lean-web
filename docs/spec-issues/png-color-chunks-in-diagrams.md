# Three color chunks that the diagrams of PNG allow only one of

**Clause**: PNG 3, June 24 2025, §5.6 Chunk ordering, figures 11 to 16, the lattice diagrams.

**What the text says.** Each of the six diagrams has one box with the words `(iCCP | cICP | sRGB)` and the sign `?`. By table 8 a bar stands between alternatives and the sign is “Zero or one”, so a datastream has at most one of the three. Table 7 says of them only that `iCCP` and `sRGB` should not be present together, and has nothing of the kind for `cICP`. Two other places expect it beside the others, §4.3 and §11.3.2.3:

> If a single image contains more than one of these chunk types, the chunk with the lowest Priority number should take precedence and any higher-numbered chunk types should be ignored.

> Unless a cICP chunk exists, a PNG datastream should contain at most one embedded profile, whether specified explicitly with an iCCP or implicitly with an sRGB chunk.

**The problem.** A datastream with `cICP` and `iCCP` breaks no rule of the text, and none of its diagrams has it. That is what an encoder writes for a decoder that does not know `cICP`.

**A datastream.** `IHDR`, `cICP`, `iCCP`, `IDAT`, `IEND`, in this order.

**What the transcription does.** §15 says that diagrams ask for nothing (“all authoring guidelines, diagrams, examples, and notes in this specification are non-normative”), so the rules are those of table 7, and the six drawings are left out. `Images.PngAnimationTest.files_conform_or_not` has such a datastream among those that conform, and `Images.PngTest.the_first_color_chunk_counts` takes the color space that has precedence.

**What the decoders do.** None was looked at: whether both chunks may be there is a question of encoders, and which one counts is what §4.3 says.

**A report would say.** §5.6, figures 11 to 16: `cICP` should be in a box of its own with `?`, like `gAMA` and `cHRM`. In one box with `iCCP` and `sRGB` it excludes them, and §4.3 and §11.3.2.3 say what to do when it is beside them.

**Known elsewhere.** Not in the third edition's [errata](https://www.w3.org/2025/06/REC-PNG-20250624-errata) of Dec 30 2026. Not reported, as far as a search of the web by keyword shows. We report nothing ourselves (spec 002 FR8).

# Slips in the Khronos Data Format Specification

**Clause**: the Khronos Data Format Specification, its sources at commit abe23d00 of Dec 29 2026; the places are in the table.

Each of these places contradicts another one of the same text, or cannot be followed as it is written.

| Place | What it says | Why that is a slip | What is read |
|---|---|---|---|
| §20.1, the partitions for two subsets, partition 35 | The texel with the index 2 is printed as the anchor | “Each anchor index corresponds to an index in the corresponding partition number …, and are indicated in bold italics in those tables”, and the table of the anchors has 8. The browsers decode with 8 | 8 |
| §20.1, the partitions for three subsets, partition 1 | Four texels are printed as anchors: 0, 3, 8 and 15 | Three subsets have three, and the tables of the anchors have 3 and 8 | 0, 3 and 8 |
| §18.3, the alpha of a texel of BC2 | The four bits come from `bits` | The number that the 8 bytes of the alpha make is called `alpha` in the line before it, and `bits` is of the colors | the alpha's 64 bits |
| §20.1, the anchors of BPTC | “In partition zero, the anchor index is always index zero” | The word means a subset here, and in the sentence after it too: the tables of the anchors have a number for each partition, zero among them | the first subset |
| §20.2, which bits of a block a variable gets | “If a ≥ b, this indicates extracting b - a + 1 bits” | For a > b this is no more than 0. The example behind it, M with 1..0, has two bits | a − b + 1 |
| §21 and §22, the order of the pixels in memory | The second row begins “b f i n”, for each block | The first one is “a e i m”, and the third “c g k o”: `i` is there twice and `j` never | “b f j n” |
| §20.2, the endpoints of a signed format that are transformed | “wrapped at the number of endpoint bits”, and as an example the sum of two endpoints, of which only these bits are taken | This gives a number without a sign, and the code for the signed format asks whether `x < 0` | the sum has a sign again |
| §22.1, the example of a color delta | “_R_<sub>d</sub> = 100b = y - 4” | There is no y; §22.9 has “100b = -4” for the same example | −4 |
| §22.1, the paint colors of the first example, red for the modifier −18 | 58 | The color is 68, and the green and the blue of the row are 18 less than theirs | 50 |
| §22.5, the example of 11 bits | 103 × 8 is written as 0110111000b, and 828 as 0110111100b | These are 440 and 444. 824 is 1100111000b, and 828 is 1100111100b | the products |
| §22.7, the second example | “assume a _base codeword_ of 65” | The next sentence has “480 = 60×8”, and the result is 470 | 60 |
| §23.12, the trits and quints | “Both these procedures ensure a valid decoding for all 128 possible values” | Quints have 7 bits. The five trits of a block have 8, with 256 values | 256 and 128 |
| §23.14.2, the table of the bits of endpoint mode 11, mode 5 | `c` has 7 bits | The row has bits 6 and 7 of `c` among those that come from elsewhere, and six come from _v_<sub>1</sub>; the code has bit 7, too | 8 bits |
| §23.14.2, the layout of endpoint mode 7 | The mode bits are M3 and M2 in _v_<sub>0</sub>, M1 and M0 in the others | The code beside it has bits 1 and 0 of `modeval` from _v_<sub>0</sub>, bit 2 from _v_<sub>1</sub> and bit 3 from _v_<sub>2</sub> | the code |
| §23.14.2, the code of endpoint mode 11 | `int shamt = (modeval >> 1) ^ 3;` | No `modeval` is there; the variable with the three mode bits is `mode` | `(mode >> 1) ^ 3` |
| §23.16, weights of whole bits | “becomes the 5-bit value C2 C1 C0 C2 C1” | The sentence before it has “to the range 0..63”, which 5 bits do not reach, and the last step makes 0..64 of that | 6 bits |
| §23.18.1, the code for `decode_rgb9e5` | `(exponent << 27) \| (Cb << 18) \| Cg << 9) \| Cr` | A parenthesis closes that nothing opens | `(Cg << 9)` |
| §23.21, the number of values of the endpoints | `num_CEM_pairs = base_CEM_class + 1 + count_bits( extra_CEM_bits )` | Each partition has the pairs of its own class, so it is `base_CEM_class + 1` for each of them, and the bits that are set on top. With several partitions the code counts that of one. Where they share one mode, §23.11 has “All color endpoint pairs are of the same type” | the values that the modes of all partitions have |
| §24.2.2, the order of the words of PVRTC1 | The offset goes up to the bit _X_<sup>_Xb_</sup>, and up to _Y_<sup>_Yb_</sup> | “Let Xb be the number of bits used to express X”, so the highest one is _Xb_ − 1 | without these bits, which are 0 |
| §24.3.3, the texel with a single bit | “the pixel at 2,4” | A word has 4 rows, and in the figure of these bits it is the one at x = 4, y = 2 | 4, 2 |

**What the transcription does.** The first two places and the code of mode 11 are corrections (`subprojects/shaders/spec-data/khronos-data-format/2026-12-29/corrections.txt`). The others are in the Lean as the last column says, for example the sign of the sum, the 6 bits and the number of values (`Shaders.DataFormat.bc6h`, `Shaders.DataFormat.Astc.weightOf`, `Shaders.DataFormat.Astc.configurationOf?`). The examples are tests with the corrected numbers. The code for `decode_rgb9e5` is not transcribed, for no interface of a browser asks for this mode.

**What others do.** Chromium 159.0.8154.112 and Firefox 162.0.2 decoded 2,048 random blocks of each of 50 formats with WebGPU on SwiftShader, on Dec 30 2026. For BC6H all numbers are the same as here. For BC7 and ASTC they differ by what they round: by less than 0.02 of a step of 8 bits, and by half a step in the linear mode of ASTC and one step with sRGB. A choice of the text counts as its two answers there, and as nothing between them: of the 2,048 blocks of ASTC for each size, in most of which only the bits of the mode were chosen so that a grid of weights comes of them, 837 to 1,159 have no legal encoding and 301 to 422 more have numbers of a high dynamic range, and both browsers give magenta for all of these. So they read the anchors, the sign of the sum, the 6 bits and the number of values as they are read here. Neither decodes the endpoint modes of a high dynamic range: those give the error color there. So nothing shows how they would read the modes 7 and 11.

**Known elsewhere.** Not searched yet.

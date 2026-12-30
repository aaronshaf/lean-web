//! Why a sentence of PNG 3 is not in the library (spec 066 FR18): every one that nobody reads and that no comment of the library quotes is left
//! out by one of these. A sentence is named by its first words.

use anyhow::Result;
use rfc_text::reading::Reading;

/// "It contains:"
pub const INTRODUCES: &str = "it only introduces what follows, and that is read";
pub const REFERS: &str = "it only says where more is to be found";
const PURPOSE: &str = "it says what something is meant for or good at, and asks for nothing";
const REASONS: &str = "it says why something is as it is, and asks for nothing";
const OVERVIEW: &str = "it sums up what other sections say in full";
const MEANING: &str = "it says what a word means, and the library uses it so";
const NOTATION: &str = "it says how the text writes something down, which the generator reads";
const FIGURE: &str = "it is about a figure, and that is a picture";
const EXAMPLE: &str = "it is an example of what other sentences say";
const LAYOUT: &str = "the table of the section says it too, and what is made from that does it";
/// The rules of table 7 are `Rule.holds`, and an order that they do not name is taken as it is.
const ORDER: &str = "it is about the order of chunks, and table 7 has all that a decoder may count on";
const FREE: &str = "it leaves a program free, and asks for nothing";
const OUTSIDE: &str = "the text says there that it does not say more";
const ZLIB: &str =
    "it says of the zlib datastream what RFC 1950 and RFC 1951 say, and `Compression` reads those";
const NOTHING: &str = "it is about numbers with a sign, and none of the text has one";
const AUTHORS: &str =
    "it is for those who make images, define chunks or write specifications, and not for a program";
/// `Encoder`, `Choice` and `Text` have all that it chooses, and what it is given.
const WRITER: &str = "it is advice for what an encoder chooses, and the library writes whatever it chose";
const EDITOR: &str =
    "it is advice for what an editor changes of its own, and the library has what it may copy and move";
const OTHERS: &str = "it is about programs that read something else than the image, or that check less";
const DISPLAY: &str = "it is about a display and how a viewer uses it, and the library gives the samples and what the datastream says of \
                       them";
const SAFETY: &str = "it is about the harm that bytes can do to a program, and what is here reads nothing outside of them and runs none";
const EXIF: &str = "it is about what is inside of an Exif profile, and that is not this text's";
const OF_C: &str = "it is about the language of the code, which `rfc_text::c` reads";
const CODE: &str = "it is about code that shows the formula above it with floating-point numbers, and examples ask for nothing";

/// Sections that have nothing else.
const SECTIONS: &[(&str, &str)] = &[
    ("§1", PURPOSE),
    ("§2", PURPOSE),
    ("§5.7.1", AUTHORS),
    ("§5.7.2", AUTHORS),
    ("§5.7.3", AUTHORS),
    ("§11.1", INTRODUCES),
    ("§13.4", AUTHORS),
    ("§14.1", AUTHORS),
    ("§15.2.2", PURPOSE),
];

/// The code of §13.16, by a line of each part.
const PARTS_OF_CODE: [&str; 7] = [
    "07  int ialpha;",
    "13  ialpha = foreground[3];",
    "15      ;",
    "27      for (i = 0; i < 3; i++) {",
    "35      }",
    "gamout = pow(comppix, outfile_gamma);",
    "linbg = pow(gcvideo, display_exponent);",
];

/// Sentences of a section by their first words, each group with its reason.
type Sentences = &'static [(&'static str, &'static [&'static str])];

const SENTENCES: &[(&str, Sentences)] = &[
    (
        "§3",
        &[
            (EXAMPLE, &["Examples include"]),
            (INTRODUCES, &["For the purposes"]),
            (
                MEANING,
                &[
                    "8-bit binary",
                    "ordering of",
                    "form an image",
                    "sequence of bytes.",
                    "member of the",
                    "For static PNG,",
                    "For animated",
                    "Thus, for animated",
                    "the final digital",
                    "power-law transfer",
                    "an image format capable of storing images with a relatively high",
                    "transfer function defined in [ITU-R-BT.2100] Table 5.",
                    "(A relative",
                    "1-dimensional",
                    "sequence of reduced",
                    "method of data",
                    "an objective",
                    "data compression algorithm",
                    "Image where",
                    "byte order in",
                    "transfer function defined in [ITU-R-BT.2100] Table 4.",
                    "(An absolute",
                    "process or device that reconstructs",
                    "process or device which",
                    "PNG datastream stored",
                    "a two-byte unsigned",
                    "intersection",
                    "number of bits",
                    "an image format capable of storing images with a relatively low",
                    "a change in",
                    "function relating",
                    "chromaticity of",
                    "deflate-style",
                    "type of check",
                    "vacuum tube",
                    "The transfer function between the",
                    "It defines the amount of light emitted",
                    "Least significant",
                    "Most significant",
                    "The transfer function between light",
                    "It defines the amount of light in",
                ],
            ),
            (PURPOSE, &["PNG allows the"]),
            (REFERS, &["SOURCE: [RFC1951]", "SOURCE: [rfc1950]"]),
        ],
    ),
    (
        "§4.2",
        &[
            (FIGURE, &["The relationships between the", "The relationships between samples,"]),
            (
                FREE,
                &[
                    "It does not",
                    "The precise",
                    "A PNG encoder may",
                    "Depending on",
                    "That transformation",
                    "(If the PNG",
                    "No specific",
                ],
            ),
            (INTRODUCES, &["Four kinds of"]),
            (MEANING, &["The source image", "The array of"]),
            (OVERVIEW, &["A PNG encoder generates", "A PNG decoder"]),
            (PURPOSE, &["This specification"]),
            (REFERS, &["Five types of"]),
        ],
    ),
    ("§4.3", &[(PURPOSE, &["However, color-aware"])]),
    ("§4.4.2", &[(WRITER, &["A suggested"])]),
    (
        "§4.4.5",
        &[(FIGURE, &["Figure 5 shows"]), (REASONS, &["Allowing only"]), (REFERS, &["See 12.4 Sample"])],
    ),
    ("§4.5", &[(INTRODUCES, &["The transformation"])]),
    ("§4.6", &[(FIGURE, &["A conceptual"]), (OVERVIEW, &["The steps refer"])]),
    ("§4.6.1", &[(FIGURE, &["The seven passes"]), (REFERS, &["See 8.", "Interlacing"])]),
    ("§4.6.3", &[(PURPOSE, &["PNG allows image", "Filtering can"]), (REFERS, &["See 7.3 Filtering."])]),
    ("§4.6.4", &[(REFERS, &["See 10.", "Compression."])]),
    (
        "§4.6.5",
        &[
            (OVERVIEW, &["Each chunk has"]),
            (PURPOSE, &["Chunking provides"]),
            (REFERS, &["See 11.", "Chunk specifications."]),
        ],
    ),
    ("§4.7", &[(FREE, &["Decoders may"]), (OVERVIEW, &["Ancillary information", "The types of"])]),
    (
        "§4.8.2",
        &[
            (INTRODUCES, &["These are:"]),
            (
                OVERVIEW,
                &[
                    "IHDR: image",
                    "PLTE: palette",
                    "IDAT: image",
                    "IEND: image",
                    "The remaining",
                    "Transparency information:",
                    "Color space information:",
                    "Textual information:",
                    "Miscellaneous information:",
                    "Time information:",
                    "Animation information:",
                ],
            ),
            (REASONS, &["Chunk types"]),
        ],
    ),
    ("§4.9", &[(PURPOSE, &["Animated PNG", "It is intended"])]),
    ("§4.9.1", &[(REFERS, &["The acTL structure", "The full layout"]), (WRITER, &["The default"])]),
    ("§4.9.2", &[(INTRODUCES, &["The tables below", "(IHDR and IEND"]), (REASONS, &["The purpose"])]),
    ("§4.9.4", &[(MEANING, &["The canvas is", "The contents"])]),
    ("§4.10", &[(REFERS, &["The error handling"])]),
    ("§5.1", &[(MEANING, &["It is the result"])]),
    ("§5.3", &[(INTRODUCES, &["Each chunk consists", "The meaning"])]),
    (
        "§5.4",
        &[
            (EXAMPLE, &["Therefore, this"]),
            (INTRODUCES, &["The semantics"]),
            (
                REASONS,
                &[
                    "Chunk types are chosen",
                    "Chunk types are assigned",
                    "These rules",
                    "PNG decoders",
                    "This choice",
                ],
            ),
            (REFERS, &["The naming rules"]),
        ],
    ),
    ("§5.5", &[(REASONS, &["Practical calculation"]), (REFERS, &["See D. Sample"])]),
    (
        "§5.6",
        &[
            (
                FIGURE,
                &[
                    "These lattice",
                    "The lines in",
                    "Chunks higher",
                    "Chunks which",
                    "The superscript",
                    "It indicates",
                    "A vertical bar",
                ],
            ),
            (INTRODUCES, &["The constraints"]),
        ],
    ),
    (
        "§6.1",
        &[
            (DISPLAY, &["Viewers are"]),
            (INTRODUCES, &["The PNG image"]),
            (REFERS, &["As explained", "The allowed", "See 4.3 Color"]),
        ],
    ),
    ("§6.2", &[(REFERS, &["See 12.3 Alpha"])]),
    ("§7.1", &[(NOTHING, &["Values explicitly"])]),
    ("§7.2", &[(REASONS, &["Permitted bit"])]),
    (
        "§7.3",
        &[
            (OVERVIEW, &["PNG standardizes"]),
            (PURPOSE, &["A filter method"]),
            (REFERS, &["See 9.", "Filtering."]),
        ],
    ),
    ("§8", &[(PURPOSE, &["This allows", "On average,"])]),
    ("§8.1", &[(FIGURE, &["Figure 4.8 shows"])]),
    (
        "§9.1",
        &[
            (FIGURE, &["The overall"]),
            (OVERVIEW, &["PNG allows for"]),
            (PURPOSE, &["However, the"]),
            (REFERS, &["See 12.7 Filter", "See 13.10 Interlacing"]),
        ],
    ),
    (
        "§9.2",
        &[
            (FIGURE, &["Figure 19 shows"]),
            (INTRODUCES, &["Filters may", "Filter method 0 defines"]),
            (NOTATION, &["Orig(y) denotes", "Recon(y) denotes"]),
            (REASONS, &["This ensures"]),
            (REFERS, &["The Paeth filter"]),
        ],
    ),
    (
        "§9.4",
        &[
            (FIGURE, &["The logic of"]),
            (NOTATION, &["Pr is the predictor"]),
            (REASONS, &["The function"]),
            (REFERS, &["The algorithm"]),
        ],
    ),
    (
        "§10.1",
        &[
            (PURPOSE, &["The zlib check", "Verifying the"]),
            (REASONS, &["Deflate compression", "The algorithm"]),
            (REFERS, &["zlib is specified", "Further details"]),
            (ZLIB, &["The compressed", "A marker bit"]),
        ],
    ),
    ("§11.2", &[(AUTHORS, &["Extension chunks", "Editors), though"]), (MEANING, &["A critical chunk"])]),
    (
        "§11.2.1",
        &[
            (INTRODUCES, &["It contains:"]),
            (REFERS, &["See 6.1 Color", "See 9.", "Filtering for", "See 8.", "Interlacing"]),
        ],
    ),
    (
        "§11.2.2",
        &[
            (DISPLAY, &["If neither PLTE"]),
            (FREE, &["There is no"]),
            (REFERS, &["(See 12.5 Suggested"]),
            (WRITER, &["It is, however,", "However, it"]),
        ],
    ),
    ("§11.2.3", &[(REFERS, &["See 9.", "Filtering and", "Compression"])]),
    (
        "§11.3",
        &[
            (FREE, &["Ancillary chunks"]),
            (INTRODUCES, &["For each ancillary"]),
            (REFERS, &["The ancillary", "This is not"]),
        ],
    ),
    ("§11.3.1.1", &[(INTRODUCES, &["The tRNS chunk contains:"])]),
    (
        "§11.3.2.1",
        &[
            (FREE, &["The cHRM chunk is"]),
            (INTRODUCES, &["The cHRM chunk contains:"]),
            (PURPOSE, &["The iCCP, and"]),
            (REFERS, &["See C. Gamma"]),
        ],
    ),
    (
        "§11.3.2.2",
        &[
            (DISPLAY, &["Adjustment for", "If the adjustment"]),
            (INTRODUCES, &["The gAMA chunk contains:"]),
            (REASONS, &["In fact specifying", "It is also necessary"]),
            (REFERS, &["See 12.1 Encoder"]),
            (WRITER, &["Applications"]),
        ],
    ),
    ("§11.3.2.3", &[(INTRODUCES, &["The iCCP chunk"]), (WRITER, &["A PNG encoder"])]),
    ("§11.3.2.4", &[(INTRODUCES, &["The sBIT chunk contains:"]), (REASONS, &["To simplify"])]),
    ("§11.3.2.5", &[(INTRODUCES, &["The sRGB chunk"])]),
    (
        "§11.3.2.6",
        &[
            (EXAMPLE, &["In a similar"]),
            (INTRODUCES, &["The cICP chunk consists", "The following", "This is done"]),
        ],
    ),
    (
        "§11.3.2.7",
        &[
            (FREE, &["The mDCV chunk may"]),
            (
                INTRODUCES,
                &[
                    "The following",
                    "Below are mDCV examples for [ITU-R-BT.2100]",
                    "Below are mDCV examples for [Display-P3]",
                ],
            ),
            (LAYOUT, &["The white point"]),
            (OUTSIDE, &["At present,"]),
            (PURPOSE, &["The mDCV chunk provides", "mDCV is typically", "The basic (cICP)"]),
            (REFERS, &["Color Primaries", "Specific examples", "For SDR images,"]),
        ],
    ),
    (
        "§11.3.2.8",
        &[
            (FREE, &["There is often"]),
            (INTRODUCES, &["If present,", "The following"]),
            (OUTSIDE, &["The method of"]),
            (PURPOSE, &["The cLLI chunk", "This is accomplished"]),
        ],
    ),
    (
        "§11.3.3.1",
        &[
            (AUTHORS, &["Keywords SHOULD", "o reasonably", "o chosen to", "Keywords of", "The RFC3339"]),
            (WRITER, &["For the Creation"]),
            (OUTSIDE, &["The actual format"]),
            (OVERVIEW, &["Text strings"]),
            (PURPOSE, &["The iTXt chunk"]),
        ],
    ),
    (
        "§11.3.3.2",
        &[
            (INTRODUCES, &["Each tEXt chunk"]),
            (LAYOUT, &["The keyword and", "The text string is", "The text string may be"]),
            (REFERS, &["The keyword indicates"]),
        ],
    ),
    (
        "§11.3.3.3",
        &[
            (INTRODUCES, &["A zTXt chunk"]),
            (LAYOUT, &["The keyword and", "The keyword is", "The compression method entry is"]),
        ],
    ),
    (
        "§11.3.3.4",
        &[(INTRODUCES, &["An iTXt chunk"]), (LAYOUT, &["The text, unlike"]), (REFERS, &["The keyword"])],
    ),
    ("§11.3.4.1", &[(INTRODUCES, &["The bKGD chunk contains:"])]),
    ("§11.3.4.2", &[(DISPLAY, &["If a viewer"]), (INTRODUCES, &["The hIST chunk contains"])]),
    ("§11.3.4.3", &[(INTRODUCES, &["It contains:"])]),
    (
        "§11.3.4.4",
        &[
            (FREE, &["There is no", "The palette name can", "The sPLT chunk may", "Similarly, sPLT"]),
            (INTRODUCES, &["The sPLT chunk contains:"]),
            (LAYOUT, &["There may be", "A PNG decoder", "The sPLT sample", "The red, green,"]),
            (WRITER, &["The exact scale", "A PNG encoder"]),
        ],
    ),
    (
        "§11.3.4.5",
        &[(FREE, &["The eXIf chunk size"]), (ORDER, &["Only one eXIf"]), (OUTSIDE, &["It is beyond"])],
    ),
    ("§11.3.4.5.1", &[(WRITER, &["While the PNG"])]),
    ("§11.3.4.5.3", &[(WRITER, &["Image editing", "Encoders should", "While encoders"])]),
    ("§11.3.5.1", &[(INTRODUCES, &["It contains:"])]),
    ("§11.3.6.1", &[(INTRODUCES, &["It contains:"])]),
    (
        "§11.3.6.2",
        &[(EXAMPLE, &["For example,"]), (FREE, &["Decoders are"]), (INTRODUCES, &["It contains:"])],
    ),
    ("§11.3.6.3", &[(INTRODUCES, &["It contains:"])]),
    ("§12", &[(INTRODUCES, &["This clause"]), (PURPOSE, &["Best results"])]),
    (
        "§12.1",
        &[
            (DISPLAY, &["This will allow"]),
            (INTRODUCES, &["A PNG encoder", "1. what value", "2. how to transform", "In this case:"]),
            (REASONS, &["This results", "Choosing a value", "Image scanners", "Their output"]),
            (REFERS, &["See C. Gamma", "See 13.13 Decoder", "See also 13.13"]),
            (
                WRITER,
                &[
                    "PNG encoders",
                    "In both cases",
                    "The value to",
                    "The transform",
                    "If the samples",
                    "An intensity",
                    "If the intensity in",
                    "If the intensity available",
                    "There is sometimes",
                    "This corresponds",
                    "If it is not",
                    "If the image",
                    "Some image renderers",
                    "The displayed",
                    "If the renderer",
                    "However, it",
                    "Computer graphics",
                    "If the PNG encoder",
                    "The encoder",
                    "This does not",
                    "However, the",
                    "It may depend",
                    "When the sample",
                    "In the case",
                    "It may be necessary",
                    "It should be",
                    "Datastream format",
                    "The data should",
                    "Gamma alteration",
                    "It is almost",
                    "If the source datastream",
                    "Some datastream",
                    "If the source file's",
                    "If the source file format",
                    "If a PNG encoder or",
                    "It is better",
                    "If a PNG encoder is",
                    "If a guess has",
                    "gamma does not",
                ],
            ),
        ],
    ),
    (
        "§12.2",
        &[
            (INTRODUCES, &["There are three", "1. the encoder", "2. the source", "3. the PNG datastream"]),
            (REFERS, &["See C. Gamma", "There are a", "See 13.14 Decoder"]),
            (
                WRITER,
                &[
                    "PNG encoders capable",
                    "If it is known",
                    "If it is possible",
                    "If this is done,",
                    "In the case",
                    "Many image editing",
                    "This is often",
                    "Such programs",
                    "If the encoder",
                    "Any colors that",
                    "If the computer",
                    "In that case,",
                    "A few image",
                    "For example,",
                    "Video created",
                    "An older but",
                    "It is not recommended",
                    "The data should",
                    "Color space",
                    "As with gamma",
                ],
            ),
        ],
    ),
    (
        "§12.3",
        &[
            (DISPLAY, &["Even decoders"]),
            (
                WRITER,
                &[
                    "The alpha channel",
                    "In the first",
                    "In the second",
                    "In this case,",
                    "Image authors",
                    "Hence, the colors",
                    "For applications",
                    "If the image",
                ],
            ),
        ],
    ),
    (
        "§12.4",
        &[(
            WRITER,
            &[
                "This method is not",
                "Since the relative",
                "When scaling",
                "This improves",
                "This is not",
                "For example,",
                "It is recommended",
            ],
        )],
    ),
    (
        "§12.5",
        &[
            (
                DISPLAY,
                &[
                    "In either case,",
                    "Suggested palettes are",
                    "The resulting",
                    "If the datastream",
                    "A PNG decoder",
                    "In a PNG datastream",
                    "The sPLT chunk",
                ],
            ),
            (EDITOR, &["It is recommended"]),
            (FREE, &["With sPLT multiple", "Whereas the", "More than 256"]),
            (INTRODUCES, &["For providing"]),
            (OUTSIDE, &["If the PLTE"]),
            (
                WRITER,
                &[
                    "When an sPLT",
                    "The frequency",
                    "(These counts",
                    "Because the",
                    "Even for indexed-color",
                    "An older method",
                    "Hence for images",
                    "This definition",
                    "For images of",
                    "A PNG encoder",
                ],
            ),
        ],
    ),
    ("§12.6", &[(OVERVIEW, &["This specification", "Interlacing provides"])]),
    (
        "§12.7",
        &[(
            WRITER,
            &[
                "Color images",
                "For low-bit-depth",
                "For truecolor",
                "If an encoder",
                "Each unique",
                "An encoder could",
                "This method",
            ],
        )],
    ),
    ("§12.9", &[(PURPOSE, &["The iTXt chunk"]), (WRITER, &["The generic"])]),
    ("§12.10.1", &[(WRITER, &["Encoders MAY"])]),
    ("§12.10.2", &[(WRITER, &["Encoders MAY"])]),
    ("§12.10.3", &[(WRITER, &["However, encoders"])]),
    (
        "§13",
        &[
            (INTRODUCES, &["This clause", "Since viewer"]),
            (MEANING, &["A viewer presents"]),
            (PURPOSE, &["However, best"]),
        ],
    ),
    (
        "§13.1",
        &[
            (FREE, &["A decoder can", "A decoder could", "The application", "An error message"]),
            (INTRODUCES, &["A PNG decoder", "Anomalous situations"]),
            (OTHERS, &["For example, a", "Another decoder", "Decoders that"]),
            (REASONS, &["PNG chunk types", "This is a specific", "Syntax errors"]),
            (REFERS, &["Errors in a", "See 5.4 Chunk"]),
            (WRITER, &["Older implementations"]),
        ],
    ),
    (
        "§13.2",
        &[
            (AUTHORS, &["Future extensions"]),
            (FREE, &["If the total"]),
            (OTHERS, &["If CRCs are", "In decoders"]),
            (REASONS, &["The compression"]),
            (REFERS, &["The PNG error", "See 10.", "Compression"]),
        ],
    ),
    (
        "§13.3",
        &[
            (AUTHORS, &["The possible", "Security issues"]),
            (EXIF, &["For the eXIf", "This requirement", "Regardless,"]),
            (OVERVIEW, &["A PNG datastream", "The iTXt, tEXt,", "The iCCP and"]),
            (REFERS, &["(See Paragraph", "See 13.2 Error"]),
            (
                SAFETY,
                &[
                    "Chunks whose",
                    "There is no known",
                    "However, a malicious",
                    "There is no additional",
                    "Every chunk",
                    "The CRC at the",
                    "The PNG signature",
                    "A decoder that",
                    "The only likely",
                    "Worse things",
                    "A poorly written",
                    "But properly",
                ],
            ),
        ],
    ),
    ("§13.5", &[(FREE, &["All ancillary"]), (REASONS, &["Testing whether", "Decoders do"])]),
    (
        "§13.6",
        &[
            (AUTHORS, &["Because other"]),
            (FREE, &["Non-square pixels", "As well as making", "For example, a viewer"]),
            (INTRODUCES, &["The scale factors"]),
        ],
    ),
    (
        "§13.7",
        &[
            (DISPLAY, &["Decoders running", "Unsupported"]),
            (INTRODUCES, &["When processing tEXt"]),
            (REFERS, &["See 13.3 Security"]),
        ],
    ),
    ("§13.8", &[(REASONS, &["It is extremely", "Some encoder"])]),
    ("§13.9", &[(REASONS, &["This implies", "Even though"]), (REFERS, &["See 7.3 Filtering."])]),
    (
        "§13.10",
        &[
            (INTRODUCES, &["This process"]),
            (REASONS, &["This produces", "An advantage", "Painting a rectangle", "This is a problem"]),
        ],
    ),
    (
        "§13.11",
        &[
            (
                DISPLAY,
                &[
                    "Viewers running",
                    "This process",
                    "A simple, fast",
                    "Palettes with",
                    "For photograph-like",
                    "The quality",
                    "This approach",
                    "PNG allows the",
                    "Therefore, high-quality",
                    "A large lookup",
                ],
            ),
            (REFERS, &["Numerous implementations", "The PNG sample"]),
        ],
    ),
    (
        "§13.12",
        &[
            (
                DISPLAY,
                &[
                    "Decoders may",
                    "For example, 16-bit",
                    "Reduction of",
                    "In many situations",
                    "(But if gamma",
                ],
            ),
            (FREE, &["A decoder need"]),
            (NOTATION, &["where"]),
            (REASONS, &["Note that linear", "This is the"]),
        ],
    ),
    (
        "§13.13",
        &[
            (
                DISPLAY,
                &[
                    "Viewers capable",
                    "For an image",
                    "A step could",
                    "However, this",
                    "If viewing conditions",
                    "It is not necessary",
                    "Instead, a lookup",
                    "This requires",
                    "For an indexed-color",
                    "If floating-point",
                    "When the incoming",
                    "The default",
                    "In systems with",
                    "Many modern",
                    "It may not be",
                    "Unfortunately,",
                    "The response",
                    "If actual measurements",
                ],
            ),
            (INTRODUCES, &["This can be", "so as to perform"]),
            (OUTSIDE, &["Such calculations"]),
            (REFERS, &["See C. Gamma", "The gamma value", "Example code"]),
        ],
    ),
    (
        "§13.14",
        &[
            (
                DISPLAY,
                &[
                    "In many cases,",
                    "This provides",
                    "But unless the",
                    "The cHRM chunk",
                    "The cHRM data",
                    "The colors can",
                    "The resulting",
                    "Decoders that",
                    "In applications",
                    "This involves",
                    "The PNG decoder",
                    "Decoders running",
                    "PNG decoders that",
                    "This will provide",
                    "Such decoders",
                    "The PostScript interpreter",
                    "PNG decoders can use",
                    "Conversion from",
                    "The weights",
                    "PNG decoders may",
                    "In this case,",
                    "The original",
                ],
            ),
            (REFERS, &["See C. Gamma", "The PostScript Language"]),
        ],
    ),
    (
        "§13.15",
        &[
            (
                DISPLAY,
                &[
                    "The background color given by the bKGD chunk will",
                    "If no bKGD chunk",
                    "The background color is",
                ],
            ),
            (REASONS, &["(Thus, bKGD", "Indeed, it will"]),
        ],
    ),
    (
        "§13.16",
        &[
            (
                CODE,
                &[
                    "The following",
                    "It assumes that",
                    "Other variants",
                    "The code allows",
                    "In practice",
                    "This code is",
                    "Variations:",
                    "If output is",
                    "Also, it becomes",
                    "Thus, line 15",
                    "Since alpha",
                    "No gamma computations",
                    "When the sample",
                    "Although this",
                    "If the original",
                    "However, some",
                    "Note that lines",
                    "If the no-alpha",
                    "Lines 28-31",
                    "Integer arithmetic",
                ],
            ),
            (DISPLAY, &["Neither approach", "Dithering full"]),
            (FREE, &["PNG decoders", "It is expected"]),
            (INTRODUCES, &["The equation"]),
            (MEANING, &["The PNG datastream"]),
            (PURPOSE, &["The alpha channel"]),
            (REASONS, &["When displaying", "Ignoring the", "(Of course,"]),
        ],
    ),
    (
        "§13.17",
        &[
            (
                DISPLAY,
                &[
                    "For viewers",
                    "If one of these",
                    "When the image",
                    "If the image",
                    "For images of",
                    "Viewers should",
                    "Viewers can",
                    "If the viewer presents",
                    "In this case",
                    "In truecolor",
                    "The frequencies",
                    "To reduce the",
                    "This amounts",
                    "If no suggested",
                    "Alternatively,",
                ],
            ),
            (OVERVIEW, &["For truecolor"]),
            (REFERS, &["See also 12.5"]),
        ],
    ),
    (
        "§14.2",
        &[
            (EDITOR, &["PNG editors that", "The Creation"]),
            (EXAMPLE, &["Two examples", "EXAMPLE Consider", "If a program"]),
            (INTRODUCES, &["The rules governing", "These rules"]),
            (MEANING, &["Ordinary image"]),
            (REASONS, &["Such problems"]),
            (REFERS, &["See also 5.4"]),
        ],
    ),
    ("§14.3.1", &[(EXAMPLE, &["For example"]), (REASONS, &["Critical chunks"])]),
    (
        "§14.3.2",
        &[
            (EXAMPLE, &["EXAMPLE It is", "Even if it is", "But it is safe"]),
            (ORDER, &["The actual ordering", "In particular,"]),
            (REFERS, &["See for example"]),
        ],
    ),
    ("§15", &[(NOTATION, &["As well as sections", "Everything else", "The key words"])]),
    (
        "§15.2.1",
        &[(PURPOSE, &["The primary", "1. to promote", "2. to promote", "3. to promote", "4. to facilitate"])],
    ),
    ("§15.3.1", &[(INTRODUCES, &["With respect"])]),
    ("§15.3.2", &[(INTRODUCES, &["A PNG encoder"])]),
    (
        "§15.3.3",
        &[(DISPLAY, &["For example,"]), (INTRODUCES, &["A PNG decoder"]), (REFERS, &["Unknown chunk"])],
    ),
    (
        "§15.3.4",
        &[(
            INTRODUCES,
            &[
                "A PNG editor",
                "It conforms to the requirements for PNG encoders.",
                "It conforms to the requirements for PNG decoders.",
            ],
        )],
    ),
    ("§D", &[(OF_C, &["The sample code", "The hints in"]), (REFERS, &["(See also ISO"])]),
];

/// Leaves them out.
pub fn leave_out(png: &mut Reading) -> Result<()> {
    for (section, why) in SECTIONS {
        png.skip_section(section, why)?;
    }
    for (section, sentences) in SENTENCES {
        for (why, beginnings) in *sentences {
            png.skip(section, why, beginnings)?;
        }
    }
    for line in PARTS_OF_CODE {
        png.leave_table("§13.16", line, CODE)?;
    }
    Ok(())
}

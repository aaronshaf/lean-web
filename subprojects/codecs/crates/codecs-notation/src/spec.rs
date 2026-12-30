//! What is particular to each text that is written in this notation: where its words say what, and what is said about it by hand.

/// A text.
pub struct Spec {
    /// How its modules are called, and how it is in citations: `Av1`.
    pub name: &'static str,
    /// The name of its input.
    pub input: &'static str,
    /// Where it is said who has read what (`readings.txt`), from the root of the repository.
    pub data: &'static str,
    /// The chapters that say in words what a decoder does. The others say what the words mean, and where the text comes from.
    pub said: &'static [&'static str],
    /// Its slips, what its words mean that the program does not read, what it asks of streams, and what makes the rest of it true.
    pub corrections: &'static str,
    pub readings: &'static str,
    pub checks: &'static str,
    pub marks: &'static str,
    /// The pieces that nothing is made of, by their section, with the reason.
    pub left_out: &'static [(&'static str, usize, &'static str)],
    /// Names in capitals that no table of the text has, by their sections.
    pub without_number: &'static [(&'static str, &'static str)],
    /// The chapters that say what a decoder does.
    pub chapters: &'static [&'static str],
    /// The chapter with tables: words define some by others.
    pub tables: &'static str,
    /// The function by which a frame ends, whose process forgets what was written for this frame alone.
    pub frame_ends: &'static str,
    /// Sections whose functions no decoder runs: one of their own, or with a point behind it all that are below it.
    pub not_run: &'static [&'static str],
    /// The tables that Lean by hand reads as they are printed, by their units.
    pub printed: &'static [&'static str],
    /// Whether its tables of numbers have small letters. In AV1 what has small letters is an array of a process, whose values are not the same each time.
    pub has_small_tables: bool,
    /// Whether the elements that a paragraph is about are in bold. Where they are not, they are the names that it begins with.
    pub has_bold_elements: bool,
    /// The section whose tables are first values: that of `x` is called `default_x`.
    pub first_values: Option<&'static str>,
    /// The piece that only names arrays with their sizes.
    pub arrays: Option<(&'static str, usize)>,
    /// What descriptors are called that are not functions of their own: `S` is how a symbol is read.
    pub descriptors: &'static [(&'static str, &'static str)],
    pub symbols: Symbols,
    /// The sections whose formulas are no process of a decoder: they are about time.
    pub formulas: &'static [&'static str],
}

/// Where a text says how its symbols are read.
pub enum Symbols {
    /// One section has the probabilities of each.
    Section(&'static str),
    Trees(Trees),
}

/// The sections that say which tree an element has, which probability each node, how a tree is gone through, and what is counted.
pub struct Trees {
    /// The section above them.
    pub parsing: &'static str,
    pub selection: &'static str,
    pub probabilities: &'static str,
    pub decoding: &'static str,
    pub counting: &'static str,
}

impl Spec {
    pub fn leaves_out(&self, section: &str, piece: usize) -> bool {
        self.left_out.iter().any(|(own, at, _)| *own == section && *at == piece)
    }

    /// Whether an array that the text writes down has the same values each time.
    pub fn is_table(&self, name: &str) -> bool {
        self.has_small_tables || name.starts_with(|c: char| c.is_ascii_uppercase())
    }

    /// Whether a section is among some, or below one of them that has a point behind it.
    pub fn is_among(all: &[&str], section: &str) -> bool {
        all.iter().any(|own| section == *own || own.ends_with('.') && section.starts_with(own))
    }
}

impl Trees {
    pub fn has(&self, section: &str) -> bool {
        [self.parsing, self.selection, self.probabilities, self.decoding, self.counting].contains(&section)
    }
}

pub const AV1: Spec = Spec {
    name: "Av1",
    input: "av1-spec",
    data: "subprojects/codecs/spec-data/av1-spec/2023-06-12",
    said: &["5", "6", "7", "8", "A", "B", "E"],
    corrections: include_str!("corrections.txt"),
    readings: include_str!("readings.txt"),
    checks: include_str!("checks.txt"),
    marks: include_str!("marks.txt"),
    left_out: &[("4.8", 1, "it shows what the notation looks like")],
    // VBI is an array, one is a slip for another name, and the others are answers of the model of decoders that have no numbers.
    without_number: &[
        ("E.4.6", "INTRA_ONLY"),
        ("E.5.1", "VBI"),
        ("E.5.2", "DECODE_BUFFER_AVAILABLE_LATE"),
        ("E.5.2", "DECODE_EXISTING_FRAME_BUF_EMPTY"),
        ("E.5.2", "DECODE_FRAME_BUF_UNAVAILABLE"),
        ("E.5.2", "DISPLAY_FRAME_LATE"),
        ("E.5.2", "VBI"),
    ],
    chapters: &["5", "6", "7", "8"],
    tables: "9.",
    frame_ends: "decode_frame_wrapup",
    // Annex E says how a decoder is judged, and 9.2 how two tables belong together.
    not_run: &["E.", "9.2"],
    // Names, layers, levels, the pairs of scan tables, and an example.
    printed: &[
        "4.10.7/table-1",
        "6.7.5/table-1",
        "6.7.5/table-2",
        "9.2/table-1",
        "A.3/table-1",
        "A.3/table-2",
        "A.3/table-3",
    ],
    has_small_tables: false,
    has_bold_elements: true,
    first_values: None,
    arrays: None,
    descriptors: &[],
    symbols: Symbols::Section("8.3.2"),
    formulas: &["6.4.3", "6.4.4", "A.3", "E."],
};

pub const VP9: Spec = Spec {
    name: "Vp9",
    input: "vp9-bitstream",
    data: "subprojects/codecs/spec-data/vp9-bitstream/0.7",
    said: &["6", "7", "8", "9", "B"],
    corrections: include_str!("vp9/corrections.txt"),
    readings: include_str!("vp9/readings.txt"),
    checks: include_str!("vp9/checks.txt"),
    marks: include_str!("vp9/marks.txt"),
    left_out: &[
        ("4.7", 1, "it shows what the notation looks like"),
        ("8.8", 1, "its last line is a sentence, and `readings.txt` says what the piece does"),
    ],
    without_number: &[],
    chapters: &["7", "8", "9"],
    tables: "10.",
    frame_ends: "",
    not_run: &[],
    printed: &["A.1/table-1"],
    has_small_tables: true,
    has_bold_elements: false,
    first_values: Some("10.5"),
    arrays: Some(("8.3", 1)),
    descriptors: &[("T", "S"), ("B", "read_bool"), ("L", "read_literal")],
    symbols: Symbols::Trees(Trees {
        parsing: "9.3",
        selection: "9.3.1",
        probabilities: "9.3.2",
        decoding: "9.3.3",
        counting: "9.3.4",
    }),
    formulas: &[],
};

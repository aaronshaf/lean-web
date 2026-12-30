//! Why a sentence of a text is not in the library (spec 003 FR8): every one that nobody reads and that no comment of the library quotes is
//! left out by one of these.

/// "The following table has …:"
pub const INTRODUCES: &str = "it only introduces what follows, and that is read";
pub const AUDIENCE: &str = "it says who the text is for";
pub const HISTORY: &str = "it says what changed since other versions of the text";
pub const REFERS: &str = "it only says where more is to be found";
pub const PURPOSE: &str = "it says what the format is meant for or good at, and asks for nothing";
pub const REASONS: &str = "it says why something is as it is, and asks for nothing";
/// The hints for those who do not know C, too.
pub const OF_C: &str = "it is about the code, which `rfc_text::c` reads";
/// They stay open in `cargo xtask coverage` until there is one, and then the library quotes them.
pub const COMPRESSOR: &str = "it is for a compressor, and there is none here yet (spec 062 FR3)";
/// What a section waits for of which something is left out for that reason.
pub const A_COMPRESSOR: &str = "what a compressor may do or has to";
pub const EXAMPLE: &str = "it explains an example, which the generator reads and a test runs";
/// "For example, the prefix code to use to decode L2 depends on the block type (1), and the literal context ID …"
pub const REPEATS: &str =
    "it says of an example what the rules of other sections say, which are quoted there";
pub const CHECKED: &str = "it says how a check value is made, and the generator makes it so and compares it";
/// The names of tables, too.
pub const DRAWN: &str = "it says how the text writes something down, which the generator reads";
pub const REMARK: &str = "it is a remark on how compressors work, and asks for nothing";
pub const FUTURE: &str = "it is about what may be done one day";
pub const NAMES: &str = "it says what a word means that the library has no use for";

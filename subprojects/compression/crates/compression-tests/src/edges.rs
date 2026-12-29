//! Zstandard frames at the edges of what RFC 8878 and the reference decoder allow: one that is still taken, and one that is a
//! byte, a symbol or a bit over it (spec 062 FR7, FR11, FR13). The random ones of the comparison seldom get there.

use anyhow::{Result, ensure};
use conformance::Case;
use serde_json::{Value, json};

use crate::case::{Format, Hex, read_hex};
use crate::golden::{refused, taken};
use crate::node::Node;
use crate::vectors::case;

struct Edge {
    name: &'static str,
    frame: &'static str,
    /// The size of what the frame decodes to, or the error.
    says: Result<usize, &'static str>,
}

/// The content of the dictionary for the frames that are about one. The beginnings of it are dictionaries of raw content too.
const DICTIONARY: &[u8] = b"ABCDEFGHIJKLMNOP";

const EDGES: [Edge; 73] = [
    // Frame_Content_Size (§3.1.1.1.4), with a window of 1 KiB: the reference decoder sees at once that there is more when the
    // size is at most that of the window, two blocks and 64 bytes, which is 3,136, and otherwise after the last block.
    Edge {
        name: "content-of-3136",
        frame: "28b52ffd8000400c000002200061022000610220006103020062",
        says: Ok(3_136),
    },
    Edge {
        name: "content-of-3137",
        frame: "28b52ffd8000410c00000220006102200061022000610b020062",
        says: Ok(3_137),
    },
    Edge {
        name: "more-than-3136",
        frame: "28b52ffd8000400c00000220006102200061022000610a020062010000",
        says: Err("error.contentSize"),
    },
    Edge {
        name: "more-than-3137",
        frame: "28b52ffd8000410c000002200061022000610220006112020062010000",
        says: Err("error.contentSize"),
    },
    Edge {
        name: "more-literals-than-3136",
        frame: "28b52ffd8000400c000002200061022000610220006124000015046200010000",
        says: Err("error.contentSize"),
    },
    Edge {
        name: "more-literals-than-3137",
        frame: "28b52ffd8000410c000002200061022000610220006124000025046200010000",
        says: Err("error.contentSize"),
    },
    // Window_Size of nothing (§3.1.1.1.2), and with it Block_Maximum_Size.
    Edge { name: "no-window-and-an-empty-block", frame: "28b52ffd2000010000", says: Ok(0) },
    Edge {
        name: "no-window-and-an-empty-rle-block",
        frame: "28b52ffd200003000061",
        says: Err("error.blockSize"),
    },
    // Block_Maximum_Size (§3.1.1.2.4): 1,024 literals, and what one sequence gives with its literals and those after it.
    Edge { name: "literals-of-a-block", frame: "28b52ffd000025000005406100", says: Ok(1_024) },
    Edge {
        name: "more-literals-than-a-block",
        frame: "28b52ffd000025000015406100",
        says: Err("error.literalsSize"),
    },
    Edge {
        name: "coded-literals-of-a-block",
        frame: "28b52ffd00008d04000a4030028010210021002100ffffffffffffffffffffffffffffffffffffffffffffffffff\
                ffffffffffffff01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff01ffffffffff\
                ffffffffffffffffffffffffffffffffffffffffffffffffffffff01ffffffffffffffffffffffffffffffffffff\
                ffffffffffffffffffffffffffff0100",
        says: Ok(1_024),
    },
    Edge {
        name: "more-coded-literals-than-a-block",
        frame: "28b52ffd00008504001a402c028010210021002100ffffffffffffffffffffffffffffffffffffffffffffffffff\
                ffffffffffffff03ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff03ffffffffff\
                ffffffffffffffffffffffffffffffffffffffffffffffffffffff03ffffffffffffffffffffffffffffffffffff\
                ffffffffffffffffffffffffff7f00",
        says: Err("error.literalsSize"),
    },
    Edge { name: "a-sequence-of-a-block", frame: "28b52ffd00004d00000861015401022dfc09", says: Ok(1_024) },
    Edge {
        name: "a-sequence-of-more-than-a-block",
        frame: "28b52ffd00004d00000861015401022dfd09",
        says: Err("error.blockSize"),
    },
    Edge {
        name: "literals-after-a-sequence-of-a-block",
        frame: "28b52ffd0000550000106162015401022dfb09",
        says: Ok(1_024),
    },
    Edge {
        name: "literals-after-a-sequence-of-more-than-a-block",
        frame: "28b52ffd0000550000106162015401022dfc09",
        says: Err("error.blockSize"),
    },
    // A stream of sequences with a bit that nothing reads (§3.1.1.3.2.1.2).
    Edge {
        name: "sequences-with-a-bit-more",
        frame: "28b52ffd00004500000861015401020008",
        says: Err("error.sequencesStream"),
    },
    // The tree of the block before the last one, which has RLE literals (§3.1.1.3.1.4).
    Edge {
        name: "a-tree-from-before-rle-literals",
        frame: "28b52ffd000054000042800184432010010d001c0000116800350000438000010d00",
        says: Ok(10),
    },
    // Weights (§4.2.1): the largest one, for codes of 12 bits, and one more; two of 2, which leave no code of the longest
    // length; and as many as there are literals but one, and one more.
    Edge { name: "weights-from-12-down", frame: "28b52ffd00006500001200028bcba9876543210300", says: Ok(1) },
    Edge {
        name: "weights-from-13-down",
        frame: "28b52ffd00006d00001240028cdcba98765432100300",
        says: Err("error.weights"),
    },
    Edge {
        name: "weights-without-a-1",
        frame: "28b52ffd00003d000012c00081220300",
        says: Err("error.weights"),
    },
    Edge { name: "255-weights", frame: "28b52ffd00006d000012400206207eff7fff01610100", says: Ok(1) },
    Edge {
        name: "256-weights",
        frame: "28b52ffd00006d000012400206207effffff01610100",
        says: Err("error.weights"),
    },
    // How many symbols the distribution of weights has (§4.2.1.2): 92 and 12, by its accuracy log.
    Edge {
        name: "92-symbols-of-weights",
        frame: "28b52ffd00009d000012c0030d10f0fbffffffffffffbf0100040300",
        says: Ok(1),
    },
    Edge {
        name: "93-symbols-of-weights",
        frame: "28b52ffd00009d000012c0030d10f0fbffffffffffffdf0100040300",
        says: Err("error.distribution"),
    },
    Edge {
        name: "12-symbols-of-weights-with-64-states",
        frame: "28b52ffd00006500001200020611e0ef1d00100300",
        says: Ok(1),
    },
    Edge {
        name: "13-symbols-of-weights-with-64-states",
        frame: "28b52ffd00006500001200020611e0ef6700100300",
        says: Err("error.distribution"),
    },
    // How many codes the three tables of the sequences have (§3.1.1.3.2.1.1).
    Edge {
        name: "36-codes-of-literals-lengths",
        frame: "28b52ffd00006d00000861019410f0fbff7f07020080",
        says: Ok(4),
    },
    Edge {
        name: "37-codes-of-literals-lengths",
        frame: "28b52ffd00006d00000861019410f0fbffff19020080",
        says: Err("error.distribution"),
    },
    Edge { name: "32-codes-of-offsets", frame: "28b52ffd00006d0000086101640110f2fbff9f010080", says: Ok(4) },
    Edge {
        name: "33-codes-of-offsets",
        frame: "28b52ffd00006d0000086101640110f2fbffbf010080",
        says: Err("error.distribution"),
    },
    Edge {
        name: "53-codes-of-match-lengths",
        frame: "28b52ffd00006d0000086101580102e0f7ffffffef80",
        says: Ok(4),
    },
    Edge {
        name: "54-codes-of-match-lengths",
        frame: "28b52ffd0000750000086101580102e0f7ffffff3f0380",
        says: Err("error.distribution"),
    },
    // Offsets (§3.1.1.4): one of Window_Size; and three bytes that begin two before the end of the dictionary, after a block of
    // so many bytes and so many literals: the block has to begin before a whole window is decoded.
    Edge {
        name: "an-offset-of-the-window",
        frame: "28b52ffd0000fa1f00614d000008620154010a000304",
        says: Ok(1_027),
    },
    Edge {
        name: "a-dictionary-after-1020-and-4",
        frame: "28b52ffd0000e21f007865000020656565650154040a000504",
        says: Ok(1_027),
    },
    Edge {
        name: "a-dictionary-after-1020-and-5",
        frame: "28b52ffd0000e21f00786d00002865656565650154050a000604",
        says: Ok(1_028),
    },
    Edge {
        name: "a-dictionary-after-1023-and-1",
        frame: "28b52ffd0000fa1f00784d000008650154010a000504",
        says: Ok(1_027),
    },
    Edge {
        name: "a-dictionary-after-1023-and-2",
        frame: "28b52ffd0000fa1f00785500001065650154020a000604",
        says: Ok(1_028),
    },
    Edge {
        name: "a-dictionary-after-1024-and-1",
        frame: "28b52ffd0000022000784d000008650154010a000604",
        says: Err("error.offset"),
    },
    // Four streams with a jump table (§3.1.1.3.1.6): they have ten bytes at least, and the table says no more than there is.
    Edge {
        name: "four-streams-of-nine-bytes",
        frame: "28b52ffd00007d000066c002801001000100010007070700",
        says: Err("error.literalsEnd"),
    },
    Edge {
        name: "four-streams-of-ten-bytes",
        frame: "28b52ffd000085000066000380100100010001000707070100",
        says: Ok(6),
    },
    Edge {
        name: "three-streams-that-are-all",
        frame: "28b52ffd000085000066000380100100010002000707070100",
        says: Err("error.literalsStream"),
    },
    Edge {
        name: "three-streams-of-more-than-all",
        frame: "28b52ffd000085000066000380100100010003000707070100",
        says: Err("error.jumpTable"),
    },
    // The largest accuracy logs (§3.1.1.3.2.1): 9, 8 and 9 for the tables of the sequences, and 6 for the weights (§4.2.1.2).
    Edge {
        name: "literals-lengths-with-512-states",
        frame: "28b52ffd00007d0000086101941400fffbff7f0702000008",
        says: Ok(4),
    },
    Edge {
        name: "literals-lengths-with-1024-states",
        frame: "28b52ffd00007d0000086101941500feefffff1d02000010",
        says: Err("error.accuracy"),
    },
    Edge {
        name: "offsets-with-256-states",
        frame: "28b52ffd000075000008610164011390fffeff67000004",
        says: Ok(4),
    },
    Edge {
        name: "offsets-with-512-states",
        frame: "28b52ffd00007d000008610164011420fffbff9f01000008",
        says: Err("error.accuracy"),
    },
    Edge {
        name: "match-lengths-with-512-states",
        frame: "28b52ffd00007d0000086101580102e47fffffffff0e0008",
        says: Ok(4),
    },
    Edge {
        name: "match-lengths-with-1024-states",
        frame: "28b52ffd00007d0000086101580102e5fffeffffff1d0010",
        says: Err("error.accuracy"),
    },
    Edge {
        name: "weights-with-128-states",
        frame: "28b52ffd00005d000012c0010522f80700400300",
        says: Err("error.accuracy"),
    },
    // Weights that are all zero, and one of 1, which gives two symbols a code of one bit (§4.2.1.3).
    Edge {
        name: "weights-of-zero-alone",
        frame: "28b52ffd00003d000012c00080000300",
        says: Err("error.weights"),
    },
    Edge {
        name: "two-weights-of-zero",
        frame: "28b52ffd00003d000012c00081000300",
        says: Err("error.weights"),
    },
    Edge { name: "one-weight-of-1", frame: "28b52ffd00003d000012c00080100300", says: Ok(1) },
    Edge { name: "one-weight-of-1-after-a-zero", frame: "28b52ffd00003d000012c00081010300", says: Ok(1) },
    // A Literals_Section (§3.1.1.3.1) that has all of its block, and one that says a byte more.
    Edge {
        name: "literals-of-all-of-a-block",
        frame: "28b52ffd00001d0000106162",
        says: Err("error.sequencesEnd"),
    },
    Edge {
        name: "literals-of-more-than-there-is",
        frame: "28b52ffd00001d0000186162",
        says: Err("error.literalsEnd"),
    },
    Edge {
        name: "coded-literals-of-all-of-a-block",
        frame: "28b52ffd00003d000012000180100300",
        says: Err("error.literalsStream"),
    },
    Edge {
        name: "coded-literals-of-more-than-there-is",
        frame: "28b52ffd00003d000012400180100300",
        says: Err("error.literalsEnd"),
    },
    // Literals whose header says that it has more bytes than the block (§3.1.1.3.1.1).
    Edge {
        name: "header-of-3-in-a-block-of-2",
        frame: "28b52ffd00001500000c00",
        says: Err("error.literalsEnd"),
    },
    Edge {
        name: "header-of-2-and-no-byte-to-repeat",
        frame: "28b52ffd00001500000500",
        says: Err("error.literalsEnd"),
    },
    Edge {
        name: "header-of-3-and-no-byte-to-repeat",
        frame: "28b52ffd00001d00000d0000",
        says: Err("error.literalsEnd"),
    },
    // That byte is asked for before the size is looked at, which is more than Block_Maximum_Size here.
    Edge {
        name: "nothing-to-repeat-too-often",
        frame: "28b52ffd0000150000f5ff",
        says: Err("error.literalsEnd"),
    },
    // Six frames of fonts, who read the decoder and broke it in ways that nothing here noticed. A magic number that begins as a
    // skippable frame's and goes on as the other one's (§3.1.1, §3.1.2), and the unused bit of a header (§3.1.1.1.1.3).
    Edge { name: "half-of-each-magic-number", frame: "50b52ffd000009000061", says: Err("error.magic") },
    Edge { name: "the-unused-bit", frame: "28b52ffd103809000061", says: Ok(1) },
    // Weights whose sum no single one more makes a power of 2 (§4.2.1).
    Edge {
        name: "weights-that-lack-two-more",
        frame: "28b52ffd00383d000012c00081130300",
        says: Err("error.weights"),
    },
    // The largest literals length code, alone in its table (§3.1.1.3.2.1.1), and 254 sequences, the most that take two bytes.
    Edge {
        name: "the-largest-code-alone",
        frame: "28b52ffd00386500000d0010610154230000000001",
        says: Ok(65_539),
    },
    Edge {
        name: "254-sequences",
        frame: "28b52ffd00382000006162636445000000fe005400000001",
        says: Ok(96_772),
    },
    // Distributions of one symbol, which the text does not allow (§4.1.1) and the reference decoder takes, and of two.
    Edge {
        name: "literals-lengths-of-1-symbol",
        frame: "28b52ffd00005500000861019410f801020080",
        says: Ok(4),
    },
    Edge {
        name: "literals-lengths-of-2-symbols",
        frame: "28b52ffd00005500000861019410f007020080",
        says: Ok(4),
    },
    Edge { name: "offsets-of-1-symbol", frame: "28b52ffd0000550000086101640110fa010080", says: Ok(4) },
    Edge { name: "offsets-of-2-symbols", frame: "28b52ffd0000550000086101640110f2070080", says: Ok(4) },
    Edge { name: "match-lengths-of-1-symbol", frame: "28b52ffd00004d0000086101580102f00380", says: Ok(4) },
    Edge { name: "match-lengths-of-2-symbols", frame: "28b52ffd00004d0000086101580102e00f80", says: Ok(4) },
];

/// A literal, and three bytes from two before the frame.
const COPY: &str = "28b52ffd00004500000865015401020006";

/// What it is with so many bytes of raw content. The text wants eight at least (§5), and the reference decoder takes fewer, as
/// long as the copy finds its bytes there.
const SHORT: [(usize, Result<usize, &str>); 4] =
    [(8, Ok(4)), (7, Ok(4)), (2, Ok(4)), (1, Err("error.offset"))];

pub fn cases(node: &mut Node) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    for Edge { name, frame, says } in &EDGES {
        let dictionary = if name.starts_with("a-dictionary") { DICTIONARY } else { &[] };
        cases.push(asked(node, (*name).to_string(), frame, dictionary, *says)?);
    }
    for (size, says) in SHORT {
        cases.push(asked(node, format!("raw-content-of-{size}"), COPY, &DICTIONARY[..size], says)?);
    }
    Ok(cases)
}

/// A case of its own, when the reference decoder says of the frame what is written here.
fn asked(
    node: &mut Node,
    name: String,
    frame: &str,
    dictionary: &[u8],
    says: Result<usize, &str>,
) -> Result<Case> {
    let mut case = case(format!("zstd/edges/{name}"), Format::Zstd, read_hex(frame)?, Value::Null);
    if !dictionary.is_empty() {
        case.request["dictionary"] = json!(Hex(dictionary.to_vec()));
    }
    match says {
        Ok(size) => {
            let case = taken(node, case)?;
            ensure!(case.expected["size"] == size, "{} decodes to {}", case.id, case.expected);
            Ok(case)
        }
        Err(error) => refused(node, case, error),
    }
}

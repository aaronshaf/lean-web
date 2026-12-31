//! Brotli streams that no encoder writes: meta-blocks of every kind, with several block types, context maps and prefix
//! codes, all of them random, and most of them valid. The elements follow RFC 7932, and now and then one breaks a rule.

use crate::bits::{Bits, Code, lengths};
use crate::random::Random;
use crate::shared::Known;

/// "in the order: 1, 2, 3, 4, 0, 5, 17, 6, 16, 7, 8, 9, 10, 11, 12, 13, 14, 15" (§3.5).
const ORDER: [usize; 18] = [1, 2, 3, 4, 0, 5, 17, 6, 16, 7, 8, 9, 10, 11, 12, 13, 14, 15];
/// The code of the lengths in the code of code lengths: a number, the first bit lowest, and how many bits it has.
const LENGTHS: [(usize, usize); 6] = [(0, 2), (7, 4), (3, 3), (2, 2), (1, 2), (15, 4)];
/// The first length of each insert length code with its extra bits, of each copy length code, and of each block count code
/// (§5, §6).
const INSERTS: [(usize, usize); 24] = [
    (0, 0),
    (1, 0),
    (2, 0),
    (3, 0),
    (4, 0),
    (5, 0),
    (6, 1),
    (8, 1),
    (10, 2),
    (14, 2),
    (18, 3),
    (26, 3),
    (34, 4),
    (50, 4),
    (66, 5),
    (98, 5),
    (130, 6),
    (194, 7),
    (322, 8),
    (578, 9),
    (1090, 10),
    (2114, 12),
    (6210, 14),
    (22594, 24),
];
const COPIES: [(usize, usize); 24] = [
    (2, 0),
    (3, 0),
    (4, 0),
    (5, 0),
    (6, 0),
    (7, 0),
    (8, 0),
    (9, 0),
    (10, 1),
    (12, 1),
    (14, 2),
    (18, 2),
    (22, 3),
    (30, 3),
    (38, 4),
    (54, 4),
    (70, 5),
    (102, 5),
    (134, 6),
    (198, 7),
    (326, 8),
    (582, 9),
    (1094, 10),
    (2118, 24),
];
const COUNTS: [(usize, usize); 26] = [
    (1, 2),
    (5, 2),
    (9, 2),
    (13, 2),
    (17, 3),
    (25, 3),
    (33, 3),
    (41, 3),
    (49, 4),
    (65, 4),
    (81, 4),
    (97, 4),
    (113, 5),
    (145, 5),
    (177, 5),
    (209, 5),
    (241, 6),
    (305, 6),
    (369, 7),
    (497, 8),
    (753, 9),
    (1265, 10),
    (2289, 11),
    (4337, 12),
    (8433, 13),
    (16625, 24),
];
/// The first insert and copy length codes of each cell of 64 commands (§5).
const CELLS: [(usize, usize); 11] =
    [(0, 0), (0, 8), (0, 0), (0, 8), (8, 0), (8, 8), (0, 16), (16, 0), (8, 16), (16, 8), (16, 16)];
/// NDBITS (appendix A).
pub const WORD_BITS: [usize; 25] =
    [0, 0, 0, 0, 10, 10, 11, 11, 10, 10, 10, 10, 10, 9, 9, 8, 7, 7, 8, 7, 7, 6, 6, 5, 5];
/// How much longer the first transformations make a word (appendix B).
pub const BUILT_IN_CHANGES: [i64; 21] = [0, 1, 2, -1, 1, 5, 1, 3, 4, 0, 5, -2, -1, 3, 2, 2, 4, 4, 3, 1, 1];
/// How many transformations there are.
pub const TRANSFORMS: usize = 121;

/// The largest distance that a symbol of the reference decoder's large windows stands for.
const LARGEST: usize = 0x7fff_fffc;

/// A prefix code that is in the stream. One with a single symbol takes no bits.
struct Symbols {
    code: Code,
    symbols: Vec<usize>,
}

impl Symbols {
    fn write(&self, bits: &mut Bits, symbol: usize) {
        if self.symbols.len() > 1 {
            self.code.write(bits, symbol);
        }
    }
}

/// `count` of the numbers below `size`, most of them below `near`.
fn choose(random: &mut Random, count: usize, near: usize, size: usize) -> Vec<usize> {
    let mut chosen = Vec::new();
    for _ in 0..4 * count {
        let end = if random.percent(85) { near.min(size) } else { size };
        let symbol = random.below(end);
        if chosen.len() < count && !chosen.contains(&symbol) {
            chosen.push(symbol);
        }
    }
    chosen
}

/// Write a prefix code for some symbols of an alphabet, whose size is `size` and as it is written `written`.
fn prefix_code(
    random: &mut Random,
    bits: &mut Bits,
    size: usize,
    written: usize,
    used: Vec<usize>,
) -> Symbols {
    let mut all = vec![0; size];
    if used.len() == 1 || used.len() <= 4 && random.percent(80) {
        let select = used.len() == 4 && random.percent(50);
        let shape: &[usize] = match (used.len(), select) {
            (1, _) => &[0],
            (2, _) => &[1, 1],
            (3, _) => &[1, 2, 2],
            (_, false) => &[2, 2, 2, 2],
            (_, true) => &[1, 2, 3, 3],
        };
        used.iter().zip(shape).for_each(|(symbol, length)| all[*symbol] = *length);
        bits.number(1, 2);
        bits.number(used.len() - 1, 2);
        let width = usize::try_from((written - 1).checked_ilog2().map_or(0, |bits| bits + 1)).unwrap_or(0);
        for symbol in &used {
            let is_wrong = random.below(500) == 0;
            bits.number(if is_wrong { random.below(1 << width) } else { *symbol }, width);
        }
        if used.len() == 4 {
            bits.bit(select);
        }
        return Symbols { code: Code::new(&all), symbols: used };
    }
    for (symbol, length) in used.iter().zip(lengths(random, used.len(), used.len(), 15)) {
        all[*symbol] = length;
    }
    let code = Code::new(&all);
    if random.below(200) == 0 {
        all[random.below(size)] = random.below(16);
    }
    let end = all.iter().rposition(|length| *length > 0).map_or(0, |last| last + 1);
    let coded = repeats(random, &all[..end]);
    let mut own: Vec<usize> = coded.iter().map(|(symbol, ..)| *symbol).collect();
    own.sort_unstable();
    own.dedup();
    let mut code_lengths = vec![0; 18];
    for (symbol, length) in own.iter().zip(lengths(random, own.len(), own.len(), 5)) {
        code_lengths[*symbol] = length;
    }
    if random.below(200) == 0 {
        code_lengths[random.below(18)] = random.below(6);
    }
    let most = ORDER.iter().position(|symbol| code_lengths[*symbol] > 0).unwrap_or(0).min(3);
    let skip = if most > 1 && random.percent(80) { most } else { 0 };
    bits.number(skip, 2);
    let mut space = 32;
    for symbol in &ORDER[skip..] {
        let length = code_lengths[*symbol];
        let (value, size) = LENGTHS[length];
        bits.number(value, size);
        space -= if length > 0 { 32 >> length } else { 0 };
        if space <= 0 {
            break;
        }
    }
    let own = Symbols { code: Code::new(&code_lengths), symbols: own };
    for (symbol, extra, count) in coded {
        own.write(bits, symbol);
        bits.number(extra, count);
    }
    Symbols { code, symbols: used }
}

/// A list of lengths in the alphabet of §3.5: symbols, each with its extra bits and their number. Runs are sometimes left as
/// they are.
fn repeats(random: &mut Random, lengths: &[usize]) -> Vec<(usize, usize, usize)> {
    let mut coded: Vec<(usize, usize, usize)> = Vec::new();
    let (mut i, mut previous) = (0, 8);
    while i < lengths.len() {
        let run = lengths[i..].iter().take_while(|length| **length == lengths[i]).count();
        let (symbol, count) = if lengths[i] == 0 { (17, 3) } else { (16, 2) };
        // The same symbol again would change how often the one before repeats.
        let is_again = coded.last().is_some_and(|(last, ..)| *last == symbol);
        if run >= 3 && (lengths[i] == 0 || lengths[i] == previous) && !is_again && random.percent(85) {
            let run = if random.percent(80) { run } else { random.within(3, run) };
            let mut digits = Vec::new();
            let mut left = run - 3;
            loop {
                digits.push((symbol, left % (1 << count), count));
                left >>= count;
                if left == 0 {
                    break;
                }
                left -= 1;
            }
            coded.extend(digits.iter().rev());
            i += run;
        } else {
            coded.push((lengths[i], 0, 0));
            previous = if lengths[i] > 0 { lengths[i] } else { previous };
            i += 1;
        }
    }
    coded
}

/// A number from 1 to 256 (§9.2).
fn count(bits: &mut Bits, value: usize) {
    bits.bit(value > 1);
    if value > 1 {
        let size = usize::try_from((value - 1).ilog2()).unwrap_or(0);
        bits.number(size, 3);
        bits.number(value - 1 - (1 << size), size);
    }
}

/// The blocks of a category of symbols (§6).
struct Blocks {
    types: usize,
    codes: Option<(Symbols, Symbols)>,
    current: usize,
    before: usize,
    left: usize,
}

impl Blocks {
    fn new(random: &mut Random, bits: &mut Bits) -> Blocks {
        let types = match random.below(20) {
            0..12 => 1,
            12..19 => random.within(2, 5),
            _ => random.within(2, 256),
        };
        count(bits, types);
        let mut blocks = Blocks { types, codes: None, current: 0, before: 1, left: 1 << 24 };
        if types > 1 {
            let own = random.within(1, 6);
            let used = choose(random, own, 5, types + 2);
            let type_code = prefix_code(random, bits, types + 2, types + 2, used);
            let own = random.within(1, 5);
            let used = choose(random, own, 6, 26);
            let count_code = prefix_code(random, bits, 26, 26, used);
            blocks.left = Blocks::length(random, bits, &count_code);
            blocks.codes = Some((type_code, count_code));
        }
        blocks
    }

    fn length(random: &mut Random, bits: &mut Bits, code: &Symbols) -> usize {
        let symbol = *random.pick(&code.symbols);
        code.write(bits, symbol);
        let (first, extra) = COUNTS[symbol];
        let more = random.below(1 << extra);
        bits.number(more, extra);
        first + more
    }

    /// Before a symbol of the category.
    fn next(&mut self, random: &mut Random, bits: &mut Bits) {
        if self.left == 0
            && let Some((types, counts)) = &self.codes
        {
            let symbol = *random.pick(&types.symbols);
            types.write(bits, symbol);
            let next = match symbol {
                0 => self.before,
                1 => (self.current + 1) % self.types,
                _ => symbol - 2,
            };
            self.before = std::mem::replace(&mut self.current, next);
            self.left = Blocks::length(random, bits, counts);
        }
        self.left = self.left.saturating_sub(1);
    }
}

/// Write how many trees there are and a context map (§7.3) for `types` block types with `contexts` contexts each, all of which
/// have the same tree if it is `flat`.
fn context_map(
    random: &mut Random,
    bits: &mut Bits,
    types: usize,
    contexts: usize,
    flat: bool,
) -> (usize, Vec<usize>) {
    let trees = match random.below(20) {
        0..9 => 1,
        9..19 => random.within(2, 6),
        _ => random.within(2, 256),
    };
    count(bits, trees);
    let size = types * contexts;
    if trees == 1 {
        return (1, vec![0; size]);
    }
    let mut map = Vec::new();
    while map.len() < size {
        let tree = if random.percent(40) { 0 } else { random.below(trees) };
        let longest = if flat { contexts } else { *random.pick(&[1, 5, 70]) };
        let run = if flat { contexts } else { random.within(1, longest) };
        map.extend(std::iter::repeat_n(tree, run.min(size - map.len())));
    }
    let is_moved = random.percent(50);
    let mut values = map.clone();
    if is_moved {
        let mut list: Vec<usize> = (0..256).collect();
        for value in &mut values {
            let place = list.iter().position(|other| *other == *value).unwrap_or(0);
            let tree = list.remove(place);
            list.insert(0, tree);
            *value = place;
        }
    }
    let runs = if random.percent(40) { 0 } else { random.within(1, 16) };
    bits.bit(runs > 0);
    if runs > 0 {
        bits.number(runs - 1, 4);
    }
    let mut coded = Vec::new();
    let mut i = 0;
    while i < size {
        let zeros = values[i..].iter().take_while(|value| **value == 0).count();
        let longest = usize::try_from(zeros.max(1).ilog2()).unwrap_or(0).min(runs);
        if longest > 0 && random.percent(90) {
            let symbol = if random.percent(80) { longest } else { random.within(1, longest) };
            let run = random.within(1 << symbol, zeros.min((2 << symbol) - 1));
            coded.push((symbol, run - (1 << symbol), symbol));
            i += run;
        } else {
            coded.push((if values[i] == 0 { 0 } else { values[i] + runs }, 0, 0));
            i += 1;
        }
    }
    if random.below(200) == 0 && runs > 0 {
        coded.push((runs, random.below(1 << runs), runs));
    }
    let mut used: Vec<usize> = coded.iter().map(|(symbol, ..)| *symbol).collect();
    used.sort_unstable();
    used.dedup();
    let code = prefix_code(random, bits, trees + runs, trees + runs, used);
    for (symbol, extra, count) in coded {
        code.write(bits, symbol);
        bits.number(extra, count);
    }
    bits.bit(is_moved);
    (trees, map)
}

/// "ndistbits" and the distance without its extra bits, for a symbol that is `s` after the direct ones (§4).
fn distance_of(npostfix: usize, ndirect: usize, s: usize) -> (usize, usize) {
    let bits = 1 + (s >> (npostfix + 1));
    let offset = ((2 + ((s >> npostfix) & 1)) << bits) - 4;
    (bits, (offset << npostfix) + (s & ((1 << npostfix) - 1)) + ndirect + 1)
}

/// The sizes of the distance alphabet: how many symbols there are, and how many as they are written (§3.3; RFC 9841 §6).
fn distance_sizes(npostfix: usize, ndirect: usize, is_large: bool) -> (usize, usize) {
    if !is_large {
        let size = 16 + ndirect + (48 << npostfix);
        return (size, size);
    }
    let fits = |group: &usize| {
        let (bits, first) = distance_of(npostfix, ndirect, ((group + 1) << npostfix) - 1);
        first + (((1 << bits) - 1) << npostfix) <= LARGEST
    };
    let groups = (0..60).take_while(fits).count();
    (16 + ndirect + (groups << npostfix), 16 + ndirect + (124 << npostfix))
}

/// What is known of the output while a stream is written: the bytes of dictionary words are not.
struct Output<'a> {
    bytes: Vec<Option<u8>>,
    window: usize,
    known: &'a Known,
    past: [usize; 4],
}

impl Output<'_> {
    /// The context of the next literal (§7.1).
    fn context(&self, mode: usize) -> usize {
        let byte = |back: usize| {
            let place = self.bytes.len().checked_sub(back);
            usize::from(place.and_then(|place| self.bytes[place]).unwrap_or(0))
        };
        let (p1, p2) = (byte(1), byte(2));
        match mode {
            0 => p1 & 0x3f,
            1 => p1 >> 2,
            2 => utf8(p1) | utf8_before(p2),
            _ => signed(p1) << 3 | signed(p2),
        }
    }

    /// The distance of a symbol below 16 (§4), which may be too small.
    fn special(&self, symbol: usize) -> Option<usize> {
        if symbol < 4 {
            return Some(self.past[symbol]);
        }
        let (from, s) = if symbol < 10 { (self.past[0], symbol - 4) } else { (self.past[1], symbol - 10) };
        let by = s / 2 + 1;
        if s.is_multiple_of(2) {
            from.checked_sub(by).filter(|distance| *distance > 0)
        } else {
            Some(from + by)
        }
    }

    /// Copy, and say whether that goes well. The context mode is that of the literals.
    fn copy(&mut self, length: usize, distance: usize, is_last: bool, mode: usize) -> bool {
        let most = self.window.min(self.bytes.len());
        let before = distance.saturating_sub(most);
        let known = &self.known.bytes;
        if before > known.len() {
            let found = self.known.find(self.context(mode), length, before - known.len() - 1);
            let is_there = found.is_some();
            self.bytes.extend(found.unwrap_or_default());
            return is_there;
        }
        if before > 0 && before < length {
            return false;
        }
        for i in 0..length {
            let byte = if before > 0 {
                Some(known[known.len() - before + i])
            } else {
                self.bytes[self.bytes.len() - distance]
            };
            self.bytes.push(byte);
        }
        if !is_last {
            self.past.rotate_right(1);
            self.past[0] = distance;
        }
        true
    }
}

/// Lut0, Lut1 and Lut2 (§7.1), by what they say of a byte.
fn utf8(p1: usize) -> usize {
    const ASCII: [u8; 128] = [
        0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8,
        12, 16, 12, 12, 20, 12, 16, 24, 28, 12, 12, 32, 12, 36, 12, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44,
        32, 32, 24, 40, 28, 12, 12, 48, 52, 52, 52, 48, 52, 52, 52, 48, 52, 52, 52, 52, 52, 48, 52, 52, 52,
        52, 52, 48, 52, 52, 52, 52, 52, 24, 12, 28, 12, 12, 12, 56, 60, 60, 60, 56, 60, 60, 60, 56, 60, 60,
        60, 60, 60, 56, 60, 60, 60, 60, 60, 56, 60, 60, 60, 60, 60, 24, 12, 28, 12, 0,
    ];
    ASCII.get(p1).map_or((p1 >> 6 & 1) << 1 | p1 & 1, |context| usize::from(*context))
}

fn utf8_before(p2: usize) -> usize {
    match u8::try_from(p2).map_or('\0', char::from) {
        '0'..='9' | 'A'..='Z' => 2,
        'a'..='z' => 3,
        ' '..='~' => 1,
        c if u32::from(c) >= 224 => 2,
        _ => 0,
    }
}

fn signed(byte: usize) -> usize {
    match byte {
        0 => 0,
        1..16 => 1,
        16..64 => 2,
        64..128 => 3,
        128..192 => 4,
        192..240 => 5,
        240..255 => 6,
        _ => 7,
    }
}

/// WBITS (§9.1; RFC 9841 §6), and the window that it stands for.
fn window(random: &mut Random, bits: &mut Bits, is_large: bool) -> usize {
    let mut wbits = random.within(10, 24);
    if is_large {
        wbits = if random.percent(95) { random.within(10, 30) } else { random.below(64) };
        bits.number(0x11, 8);
        bits.number(wbits, 6);
    } else {
        match wbits {
            16 => bits.number(0, 1),
            17 => bits.number(1, 7),
            18.. => bits.number((wbits - 17) << 1 | 1, 4),
            _ => bits.number((wbits - 8) << 4 | 1, 7),
        }
    }
    (1_usize << wbits).saturating_sub(16)
}

/// A stream of some meta-blocks, with dictionaries that both sides know.
pub fn stream(random: &mut Random, is_large: bool, known: &Known) -> Vec<u8> {
    let mut bits = Bits::default();
    let window = window(random, &mut bits, is_large);
    let mut out = Output { bytes: Vec::new(), window, known, past: [4, 11, 15, 16] };
    let blocks = random.within(1, 4);
    for block in 1..=blocks {
        let is_last = block == blocks && random.percent(70);
        match random.below(10) {
            0 => metadata(random, &mut bits, is_last),
            1 if !is_last => uncompressed(random, &mut bits, &mut out),
            _ => compressed(random, &mut bits, is_last, is_large, &mut out),
        }
        if is_last {
            return pad(random, bits).into_bytes();
        }
    }
    bits.number(3, 2);
    pad(random, bits).into_bytes()
}

/// Bits up to the next byte, which have to be zeros.
fn pad(random: &mut Random, bits: Bits) -> Bits {
    let mut bits = bits;
    let is_wrong = random.percent(1);
    while !bits.is_aligned() {
        bits.bit(is_wrong && random.percent(50));
    }
    bits
}

fn metadata(random: &mut Random, bits: &mut Bits, is_last: bool) {
    bits.bit(is_last);
    if is_last {
        bits.bit(false);
    }
    bits.number(3, 2);
    bits.bit(random.percent(2));
    let length = *random.pick(&[0, 1, 2, 3, 256, 257]);
    let least = usize::from(length > 0) + usize::from(length > 256);
    let size = if length > 0 && random.percent(2) { least + 1 } else { least };
    bits.number(size, 2);
    if length > 0 {
        bits.number(length - 1, 8 * size);
    }
    *bits = pad(random, std::mem::take(bits));
    (0..length).for_each(|_| bits.number(usize::from(random.byte()), 8));
}

/// MNIBBLES and MLEN.
fn length(random: &mut Random, bits: &mut Bits, length: usize) {
    let least = (4..6).find(|nibbles| length <= 1 << (4 * nibbles)).unwrap_or(6);
    let nibbles = if least < 6 && random.percent(1) { least + 1 } else { least };
    bits.number(nibbles - 4, 2);
    bits.number(length - 1, 4 * nibbles);
}

fn uncompressed(random: &mut Random, bits: &mut Bits, out: &mut Output) {
    let size = *random.pick(&[1, 2, 5, 30]);
    bits.bit(false);
    length(random, bits, size);
    bits.bit(true);
    *bits = pad(random, std::mem::take(bits));
    for _ in 0..size {
        let byte = random.byte();
        bits.number(usize::from(byte), 8);
        out.bytes.push(Some(byte));
    }
}

fn compressed(random: &mut Random, bits: &mut Bits, is_last: bool, is_large: bool, out: &mut Output) {
    let mut header = Bits::default();
    let [mut literals, mut commands, mut distances] = [0; 3].map(|_| Blocks::new(random, &mut header));
    let npostfix = random.below(4);
    let ndirect = if random.percent(50) { 0 } else { random.below(16) << npostfix };
    header.number(npostfix, 2);
    header.number(ndirect >> npostfix, 4);
    let modes: Vec<usize> = (0..literals.types).map(|_| random.below(4)).collect();
    modes.iter().for_each(|mode| header.number(*mode, 2));
    // Where the context does not matter, there may be words whose bytes are not known.
    let is_flat = random.percent(50);
    let (literal_trees, literal_map) = context_map(random, &mut header, literals.types, 64, is_flat);
    let (distance_trees, distance_map) = context_map(random, &mut header, distances.types, 4, false);
    let mut codes = |count: usize, near: usize, size: usize, written: usize| -> Vec<Symbols> {
        let code = |_| {
            let own = *random.pick(&[1, 2, 3, 4, 6, 12, 30]);
            let used = choose(random, own, near, size);
            prefix_code(random, &mut header, size, written, used)
        };
        (0..count).map(code).collect()
    };
    let literal_codes = codes(literal_trees, 256, 256, 256);
    let command_codes = codes(commands.types, 704, 704, 704);
    let (size, written) = distance_sizes(npostfix, ndirect, is_large);
    let distance_codes = codes(distance_trees, 20 + ndirect + (8 << npostfix), size, written);

    let mut body = Bits::default();
    let start = out.bytes.len();
    for _ in 0..random.within(1, 30) {
        commands.next(random, &mut body);
        let code = &command_codes[commands.current];
        // Commands with many literals are rare in what is short.
        let small = (0..8)
            .map(|_| *random.pick(&code.symbols))
            .min_by_key(|s| CELLS[s / 64].0 + CELLS[s / 64].1 / 16);
        let symbol = small.unwrap_or(0);
        code.write(&mut body, symbol);
        let mut length = |(first, extra): (usize, usize)| {
            let more = random.small(extra, 8);
            body.number(more, extra);
            first + more
        };
        let insert = length(INSERTS[CELLS[symbol / 64].0 + symbol / 8 % 8]);
        let copy = length(COPIES[CELLS[symbol / 64].1 + symbol % 8]);
        for _ in 0..insert {
            literals.next(random, &mut body);
            let context = out.context(modes[literals.current]);
            let code = &literal_codes[literal_map[64 * literals.current + context]];
            let symbol = *random.pick(&code.symbols);
            code.write(&mut body, symbol);
            out.bytes.push(u8::try_from(symbol).ok());
        }
        if out.bytes.len() - start > 20_000 || insert > 0 && random.percent(3) {
            break;
        }
        let (mut distance, mut is_again) = (Some(out.past[0]), true);
        if symbol >= 128 {
            distances.next(random, &mut body);
            let code = &distance_codes[distance_map[4 * distances.current + (copy - 2).min(3)]];
            let most = out.window.min(out.bytes.len()) + out.known.bytes.len();
            let first = |symbol: usize| match symbol {
                0..16 => out.special(symbol).unwrap_or(usize::MAX),
                s if s < 16 + ndirect => s - 15,
                s => distance_of(npostfix, ndirect, s - 16 - ndirect).1,
            };
            // Most distances stay within what there is, or go to words where that does no harm.
            let candidates: Vec<usize> = (0..8).map(|_| *random.pick(&code.symbols)).collect();
            let near = candidates.iter().find(|symbol| first(**symbol) <= most && !random.percent(5));
            let symbol = *near.unwrap_or(&candidates[0]);
            code.write(&mut body, symbol);
            is_again = symbol == 0;
            distance = if symbol < 16 { out.special(symbol) } else { Some(first(symbol)) };
            if symbol >= 16 + ndirect {
                let (extra, _) = distance_of(npostfix, ndirect, symbol - 16 - ndirect);
                let more = random.small(extra, 17);
                body.number(more, extra);
                distance = distance.map(|distance| distance + (more << npostfix));
            }
        }
        // What follows something that is wrong is not looked at.
        let mode = modes[literals.current];
        if !distance.is_some_and(|distance| out.copy(copy, distance, is_again, mode)) {
            break;
        }
    }
    let mut size = (out.bytes.len() - start).max(1);
    if random.percent(3) {
        size = (size + random.below(8)).saturating_sub(4).max(1);
    }
    bits.bit(is_last);
    if is_last {
        bits.bit(false);
    }
    length(random, bits, size);
    if !is_last {
        bits.bit(false);
    }
    bits.extend(&header);
    bits.extend(&body);
}

/// A stream with many references to words, those of all static dictionaries that both sides know, and to the bytes before the output: some bytes, and a
/// meta-block with one type of blocks, whose codes have all short commands and all distances.
pub fn words_of(random: &mut Random, is_large: bool, known: &Known) -> Vec<u8> {
    let mut bits = Bits::default();
    let window = window(random, &mut bits, is_large);
    let mut out = Output { bytes: Vec::new(), window, known, past: [4, 11, 15, 16] };
    if random.percent(70) {
        uncompressed(random, &mut bits, &mut out);
    }
    let mut header = Bits::default();
    (0..3).for_each(|_| count(&mut header, 1));
    header.number(0, 6);
    let mode = random.below(4);
    header.number(mode, 2);
    (0..2).for_each(|_| count(&mut header, 1));
    let mut used = Vec::new();
    for _ in 0..random.within(1, 12) {
        let byte = usize::from(random.byte());
        if !used.contains(&byte) {
            used.push(byte);
        }
    }
    let literals = prefix_code(random, &mut header, 256, 256, used);
    // Up to three literals, and copies of 2 to 53 bytes, each with a distance of its own.
    let commands: Vec<usize> =
        (0..4).flat_map(|insert| (0..16).map(move |copy| command_of(insert, copy))).collect();
    let commands = prefix_code(random, &mut header, 704, 704, commands);
    let (size, written) = distance_sizes(0, 0, is_large);
    let distances = prefix_code(random, &mut header, size, written, (0..size).collect());

    let mut body = Bits::default();
    let start = out.bytes.len();
    for _ in 0..random.within(1, 12) {
        // Only what stands there tells the context, and some words are not known here.
        let is_known = |out: &Output| out.bytes.iter().rev().take(2).all(Option::is_some);
        let insert = if known.has_contexts() && !is_known(&out) { 2 } else { random.within(0, 3) };
        let own: Vec<usize> = (0..insert).map(|_| *random.pick(&literals.symbols)).collect();
        out.bytes.extend(own.iter().map(|symbol| u8::try_from(*symbol).ok()));
        let most = out.window.min(out.bytes.len());
        let (length, distance) = if most + known.bytes.len() > 0 && random.percent(25) {
            (random.within(2, 20), random.within(1, most + known.bytes.len()))
        } else {
            let order = known.order(out.context(mode));
            let place = random.below(order.len());
            let lengths: Vec<usize> =
                (4..=31).filter(|length| known.references(order[place], *length) > 0).collect();
            // Lengths that a dictionary has no words of are rare.
            let length = if lengths.is_empty() || random.percent(3) {
                random.within(2, 33)
            } else {
                *random.pick(&lengths)
            };
            let before: usize = order[..place].iter().map(|one| known.references(*one, length)).sum();
            let own = known.references(order[place], length);
            // Of the built-in transformations only the first ones have a size that is known here.
            let own = own.min(BUILT_IN_CHANGES.len() << known.bits(order[place], length));
            let id = if random.percent(97) { random.below(own) } else { own + random.below(3) };
            (length, most + known.bytes.len() + 1 + before + id)
        };
        let copy = COPIES.iter().rposition(|(first, _)| *first <= length).unwrap_or(0);
        commands.write(&mut body, command_of(insert, copy));
        let (first, extra) = COPIES[copy];
        body.number(length - first, extra);
        own.iter().for_each(|symbol| literals.write(&mut body, *symbol));
        let s = (0..size - 16).rfind(|s| distance_of(0, 0, *s).1 <= distance).unwrap_or(0);
        distances.write(&mut body, 16 + s);
        let (extra, first) = distance_of(0, 0, s);
        body.number(distance - first, extra);
        if !out.copy(length, distance, false, mode) {
            break;
        }
    }
    let mut size = (out.bytes.len() - start).max(1);
    if random.percent(3) {
        size = (size + random.below(8)).saturating_sub(4).max(1);
    }
    bits.number(1, 2);
    length(random, &mut bits, size);
    bits.extend(&header);
    bits.extend(&body);
    pad(random, bits).into_bytes()
}

/// The symbol of a command with an insert length code below 8 and a copy length code below 16, whose distance is written (§5).
fn command_of(insert: usize, copy: usize) -> usize {
    [128, 192][copy / 8] + 8 * insert + copy % 8
}

/// The bytes before the words of a stream, as many as its window has, so that distances do not depend on how long the words are.
const BEFORE: usize = 1_008;

/// A stream that gives words of the static dictionary, those `indexes` of the ones with `length` bytes, each with the same
/// transformation. It does not say how long they are then: it asks for more after the last one.
pub fn words(length: usize, transform: usize, indexes: impl Iterator<Item = usize>) -> Vec<u8> {
    let mut bits = Bits::default();
    // WBITS is 10. A meta-block without compression fills the window.
    bits.number(0x21, 7);
    bits.number(0, 3);
    bits.number(BEFORE - 1, 16);
    bits.bit(true);
    while !bits.is_aligned() {
        bits.bit(false);
    }
    (0..BEFORE).for_each(|_| bits.number(usize::from(b'.'), 8));
    // The last meta-block, of 16 MiB: one block type for each category, no postfix, no direct distances, a context mode, and
    // one tree for each category.
    bits.number(1, 2);
    bits.number(2, 2);
    bits.number(0xff_ffff, 24);
    (0..3).for_each(|_| count(&mut bits, 1));
    bits.number(0, 6 + 2);
    (0..2).for_each(|_| count(&mut bits, 1));
    let single = |bits: &mut Bits, symbol: usize, width: usize| {
        bits.number(1, 4);
        bits.number(symbol, width);
    };
    single(&mut bits, 0, 8);
    // The command without literals that copies as much.
    let code = COPIES.iter().rposition(|(first, _)| *first <= length).unwrap_or(0);
    single(&mut bits, [128, 192, 384][code / 8] + code % 8, 10);
    // Each symbol of the distance alphabet has a code of six bits.
    bits.number(0, 2);
    let six = [(1, 0), (2, 0), (3, 0), (4, 0), (0, 0), (5, 0), (17, 0), (6, 1), (16, 1)];
    six.iter().for_each(|(_, length)| bits.number(LENGTHS[*length].0, LENGTHS[*length].1));
    let own = Code::new(&[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]);
    let mut left = 64;
    own.write(&mut bits, 6);
    left -= 1;
    while left > 0 {
        // As many again as 16 can say, and the rest one by one.
        if left >= 6 {
            own.write(&mut bits, 16);
            bits.number(3, 2);
            left -= 6;
            own.write(&mut bits, 6);
            left -= 1;
        } else {
            own.write(&mut bits, 6);
            left -= 1;
        }
    }
    let distances = Code::new(&[6; 64]);
    let (first, extra) = COPIES[code];
    for index in indexes {
        bits.number(length - first, extra);
        let distance = BEFORE + 1 + index + (transform << WORD_BITS[length]);
        let s = (0..48).rfind(|s| distance_of(0, 0, *s).1 <= distance).unwrap_or(0);
        distances.write(&mut bits, 16 + s);
        let (extra, first) = distance_of(0, 0, s);
        bits.number(distance - first, extra);
    }
    bits.into_bytes()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR5: a run of lengths is written as the example of §3.5 has it: "Codes 7, 16 (+2 bits 11), 16 (+2 bits 10) will
    /// expand to 22 code lengths of 7".
    #[test]
    fn runs_are_those_of_the_standard() {
        let coded = (0..100).map(|seed| repeats(&mut Random(seed), &[7; 22])).collect::<Vec<_>>();
        assert!(coded.contains(&vec![(7, 0, 0), (16, 3, 2), (16, 2, 2)]), "{coded:?}");
    }

    /// spec 062 FR5, FR9: the sizes of the distance alphabet are RFC 7932's, and those of the reference decoder's table for
    /// large windows.
    #[test]
    fn distance_alphabets_have_their_sizes() {
        assert_eq!(distance_sizes(0, 0, false), (64, 64));
        assert_eq!(distance_sizes(3, 120, false), (520, 520));
        assert_eq!(distance_sizes(0, 0, true), (74, 140));
    }

    /// spec 062 FR5: a number from 1 to 256 has as many bits as the table of §9.2 says.
    #[test]
    fn counts_have_their_lengths() {
        let size = |value: usize| {
            let mut bits = Bits::default();
            count(&mut bits, value);
            bits.len()
        };
        assert_eq!([1, 2, 3, 4, 5, 8, 9, 128, 129, 256].map(size), [1, 4, 5, 5, 6, 6, 7, 10, 11, 11]);
    }
}

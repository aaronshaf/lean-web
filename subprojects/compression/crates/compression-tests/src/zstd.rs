//! Zstandard frames that no encoder writes: blocks of every type, and literals and sequences with every mode of their
//! tables, all of them random (RFC 8878). What a frame decodes to is known from writing it. Now and then one breaks a rule,
//! and then it is not.

use crate::bits::{Bits, lengths};
use crate::random::{Random, text};

/// The first length and the number of extra bits of each code after those that stand for one length (§3.1.1.3.2.1.1).
const LITERALS_LENGTHS: [(usize, usize); 20] = [
    (16, 1),
    (18, 1),
    (20, 1),
    (22, 1),
    (24, 2),
    (28, 2),
    (32, 3),
    (40, 3),
    (48, 4),
    (64, 6),
    (128, 7),
    (256, 8),
    (512, 9),
    (1_024, 10),
    (2_048, 11),
    (4_096, 12),
    (8_192, 13),
    (16_384, 14),
    (32_768, 15),
    (65_536, 16),
];
const MATCH_LENGTHS: [(usize, usize); 21] = [
    (35, 1),
    (37, 1),
    (39, 1),
    (41, 1),
    (43, 2),
    (47, 2),
    (51, 3),
    (59, 3),
    (67, 4),
    (83, 4),
    (99, 5),
    (131, 7),
    (259, 8),
    (515, 9),
    (1_027, 10),
    (2_051, 11),
    (4_099, 12),
    (8_195, 13),
    (16_387, 14),
    (32_771, 15),
    (65_539, 16),
];

/// What there is of each of the three types of symbols, in the order of their tables: literals lengths, offsets, match
/// lengths.
struct Kind {
    /// How many codes there are.
    codes: usize,
    /// The largest accuracy log (§3.1.1.3.2.1).
    longest: usize,
    /// The default distribution and its accuracy log (§3.1.1.3.2.2).
    default: (usize, &'static [i32]),
}

const KINDS: [Kind; 3] = [
    Kind {
        codes: 36,
        longest: 9,
        default: (
            6,
            &[
                4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 1, 1, 1, 1,
                1, -1, -1, -1, -1,
            ],
        ),
    },
    Kind {
        codes: 32,
        longest: 8,
        default: (
            5,
            &[1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1],
        ),
    },
    Kind {
        codes: 53,
        longest: 9,
        default: (
            6,
            &[
                1, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
                1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1,
            ],
        ),
    },
];

/// The largest block (§3.1.1.2.4).
const BLOCK: usize = 128 << 10;

/// Fields of a stream that is read from its end, in the order in which they are read (§4.1).
#[derive(Default)]
struct Backward(Vec<(usize, usize)>);

impl Backward {
    fn number(&mut self, value: usize, size: usize) {
        self.0.push((value, size));
    }

    /// The stream, with "a single 1 bit" after its last one.
    fn into_bytes(self) -> Vec<u8> {
        let mut bits = Bits::default();
        self.0.iter().rev().for_each(|(value, size)| bits.number(*value, *size));
        bits.bit(true);
        bits.into_bytes()
    }
}

/// The largest power of 2 that is not more than a number, by its exponent.
fn log(number: usize) -> usize {
    usize::try_from(number.max(1).ilog2()).unwrap_or(0)
}

// ---- FSE (§4.1) ----

#[derive(Clone, Copy)]
struct Cell {
    symbol: usize,
    bits: usize,
    base: usize,
}

/// A decoding table.
#[derive(Clone)]
struct Table {
    log: usize,
    cells: Vec<Cell>,
}

impl Table {
    /// The table of a distribution, by the words of §4.1.1.
    fn new(accuracy: usize, points: &[i32]) -> Table {
        let size = 1 << accuracy;
        let mut symbols = vec![0; size];
        // "starting from the end of the table and retreating"
        let mut end = size;
        for (symbol, _) in points.iter().enumerate().filter(|(_, points)| **points < 0) {
            end -= 1;
            symbols[end] = symbol;
        }
        let mut position = 0;
        for (symbol, count) in points.iter().enumerate() {
            for _ in 0..(*count).max(0) {
                symbols[position] = symbol;
                loop {
                    position = (position + (size >> 1) + (size >> 3) + 3) & (size - 1);
                    if position < end || end == 0 {
                        break;
                    }
                }
            }
        }
        let mut cells: Vec<Cell> =
            symbols.iter().map(|symbol| Cell { symbol: *symbol, bits: 0, base: 0 }).collect();
        for (symbol, _) in points.iter().enumerate().filter(|(_, points)| **points != 0) {
            let states: Vec<usize> = (0..size).filter(|state| symbols[*state] == symbol).collect();
            // "The space of probabilities is divided into 8 equal parts": as many as the next power of 2, and the lowest
            // states "count double" to reach it.
            let shares = states.len().next_power_of_two();
            let (double, single) = states.split_at(shares - states.len());
            let bits = accuracy - log(shares);
            let mut base = 0;
            // "Baseline is assigned starting from the higher states using fewer bits"
            for (states, bits) in [(single, bits), (double, bits + 1)] {
                for state in states {
                    cells[*state] = Cell { symbol, bits, base };
                    base += 1 << bits;
                }
            }
        }
        Table { log: accuracy, cells }
    }

    /// The table of RLE_Mode.
    fn single(symbol: usize) -> Table {
        Table { log: 0, cells: vec![Cell { symbol, bits: 0, base: 0 }] }
    }

    fn has(&self, symbol: usize) -> bool {
        self.cells.iter().any(|cell| cell.symbol == symbol)
    }

    /// The state that gives a symbol and after which the next one is `next`, with the bits that lead there.
    fn before(&self, symbol: usize, next: usize) -> (usize, usize, usize) {
        let leads =
            |cell: &Cell| cell.symbol == symbol && (cell.base..cell.base + (1 << cell.bits)).contains(&next);
        let state = self.cells.iter().position(leads).unwrap_or(0);
        let Cell { bits, base, .. } = self.cells[state];
        (state, next.saturating_sub(base), bits)
    }

    /// One of the states that give a symbol, when nothing says what comes after it. `updates` says whether it needs bits for
    /// that.
    fn last(&self, random: &mut Random, symbol: usize, updates: bool) -> Option<usize> {
        let of =
            |state: &usize| self.cells[*state].symbol == symbol && (self.cells[*state].bits > 0 || !updates);
        let states: Vec<usize> = (0..self.cells.len()).filter(of).collect();
        (!states.is_empty()).then(|| *random.pick(&states))
    }
}

/// A distribution that gives a probability to each of the symbols that are used, and to some others below `end`, with an
/// accuracy log of at most `longest`.
fn distribution(random: &mut Random, used: &[usize], end: usize, longest: usize) -> (usize, Vec<i32>) {
    let mut present = used.to_vec();
    for _ in 0..*random.pick(&[0, 0, 1, 3, 20]) {
        present.push(random.below(end));
    }
    present.sort_unstable();
    present.dedup();
    let least = log(present.len().next_power_of_two()).max(5);
    let accuracy = random.within(least.min(longest), longest);
    present.truncate(1 << accuracy);
    let mut points = vec![0; present.last().map_or(0, |last| last + 1)];
    let mut left = (1 << accuracy) - present.len();
    let low = *random.pick(&[0, 10, 60]);
    let mut heavy = Vec::new();
    for symbol in &present {
        let is_low = random.percent(low);
        points[*symbol] = if is_low { -1 } else { 1 };
        if !is_low {
            heavy.push(*symbol);
        }
    }
    if heavy.is_empty() && left > 0 {
        points[present[0]] = 1;
        heavy.push(present[0]);
    }
    while left > 0 {
        let more = random.within(1, left);
        points[*random.pick(&heavy)] += i32::try_from(more).unwrap_or(0);
        left -= more;
    }
    (accuracy, points)
}

/// "FSE Table Description" (§4.1.1).
fn describe(accuracy: usize, points: &[i32]) -> Vec<u8> {
    let mut bits = Bits::default();
    bits.number(accuracy - 5, 4);
    let mut left = 1_i32 << accuracy;
    let mut i = 0;
    while left > 0 {
        let value = usize::try_from(points[i] + 1).unwrap_or(0);
        // "the decoder may read any value from 0 to" the points that are left and one
        let most = usize::try_from(left + 1).unwrap_or(0);
        let size = log(most) + 1;
        let small = (1 << size) - 1 - most;
        if value < small {
            bits.number(value, size - 1);
        } else {
            let is_high = value >> (size - 1) == 1;
            bits.number(if is_high { value + small } else { value }, size);
        }
        left -= points[i].abs();
        i += 1;
        if value == 1 {
            let mut zeros = points[i..].iter().take_while(|points| **points == 0).count();
            i += zeros;
            // "If it is a 3, another 2-bit repeat flag follows, and so on."
            while zeros >= 3 {
                bits.number(3, 2);
                zeros -= 3;
            }
            bits.number(zeros, 2);
        }
    }
    bits.into_bytes()
}

// ---- Huffman codes of literals (§4.2) ----

#[derive(Clone)]
struct Huffman {
    /// How long each literal's code is, 0 for none, and the code.
    codes: Vec<(usize, usize)>,
}

impl Huffman {
    /// The codes for some lengths: "starting from the lowest Weight, prefix codes are distributed in sequential order"
    /// (§4.2.1.3).
    fn new(lengths: &[usize]) -> Huffman {
        let depth = lengths.iter().max().copied().unwrap_or(0);
        let mut codes: Vec<(usize, usize)> = lengths.iter().map(|length| (*length, 0)).collect();
        let mut position = 0;
        for length in (1..=depth).rev() {
            for code in codes.iter_mut().filter(|(own, _)| *own == length) {
                code.1 = position >> (depth - length);
                position += 1 << (depth - length);
            }
        }
        Huffman { codes }
    }

    /// Codes for the literals that are used and some more, of `longest` bits at most.
    fn random(random: &mut Random, used: &[u8], longest: usize) -> Huffman {
        let mut present: Vec<usize> = used.iter().map(|literal| usize::from(*literal)).collect();
        for _ in 0..*random.pick(&[1, 1, 2, 5, 40]) {
            present.push(random.below(256));
        }
        present.sort_unstable();
        present.dedup();
        if present.len() == 1 {
            present.push((present[0] + 1) % 256);
        }
        let mut all = vec![0; 256];
        for (symbol, length) in present.iter().zip(lengths(random, present.len(), present.len(), longest)) {
            all[*symbol] = length;
        }
        Huffman::new(&all)
    }

    fn has(&self, literals: &[u8]) -> bool {
        literals.iter().all(|literal| self.codes[usize::from(*literal)].0 > 0)
    }

    /// "Huffman Tree Description" (§4.2.1), in one of its two forms, unless there are too many weights for the one and too
    /// many bytes for the other.
    fn describe(&self, random: &mut Random) -> Option<Vec<u8>> {
        let depth = self.codes.iter().map(|(length, _)| *length).max()?;
        let last = self.codes.iter().rposition(|(length, _)| *length > 0)?;
        let weights: Vec<usize> = self.codes[..last]
            .iter()
            .map(|(length, _)| if *length > 0 { depth + 1 - length } else { 0 })
            .collect();
        let is_short = weights.len() <= 128;
        if weights.len() > 1 && (!is_short || random.percent(50)) {
            for _ in 0..3 {
                if let Some(series) = compress_weights(random, &weights)
                    && let Some(size) = u8::try_from(series.len()).ok().filter(|size| *size < 128)
                {
                    return Some([vec![size], series].concat());
                }
            }
        }
        // "the first weight taking the top 4 bits and the second taking the bottom 4"
        let pairs = weights.chunks(2).map(|pair| pair[0] << 4 | pair.get(1).copied().unwrap_or(0));
        let direct = std::iter::once(127 + weights.len()).chain(pairs);
        is_short.then(|| direct.filter_map(|byte| u8::try_from(byte).ok()).collect())
    }

    /// A stream of literals (§4.2.2).
    fn stream(&self, literals: &[u8]) -> Vec<u8> {
        let mut stream = Backward::default();
        for literal in literals {
            let (length, code) = self.codes[usize::from(*literal)];
            stream.number(code, length);
        }
        stream.into_bytes()
    }
}

/// The weights that a distribution may have: from 0 to 11.
const WEIGHTS: usize = 12;

/// "FSE Compression of Huffman Weights" (§4.2.1.2): two states that "take turns decoding a single symbol". The bits are over
/// where the state of the weight before the last one would need some.
fn compress_weights(random: &mut Random, weights: &[usize]) -> Option<Vec<u8>> {
    let mut used = weights.to_vec();
    used.sort_unstable();
    used.dedup();
    let (accuracy, points) = distribution(random, &used, WEIGHTS, 6);
    let table = Table::new(accuracy, &points);
    let count = weights.len();
    let mut states = vec![0; count];
    states[count - 1] = table.last(random, weights[count - 1], false)?;
    states[count - 2] = table.last(random, weights[count - 2], true)?;
    let mut updates = Vec::new();
    for i in (0..count - 2).rev() {
        let (state, value, bits) = table.before(weights[i], states[i + 2]);
        states[i] = state;
        updates.push((value, bits));
    }
    let mut stream = Backward::default();
    stream.number(states[0], accuracy);
    stream.number(states[1], accuracy);
    updates.iter().rev().for_each(|(value, bits)| stream.number(*value, *bits));
    Some([describe(accuracy, &points), stream.into_bytes()].concat())
}

// ---- Dictionaries (§5) ----

/// What a compressed block leaves for the next one, and a dictionary for the first one.
#[derive(Clone)]
struct Entropy {
    huffman: Option<Huffman>,
    tables: Option<[Table; 3]>,
    recent: [usize; 3],
}

/// Something that both sides know.
pub struct Dictionary {
    pub bytes: Vec<u8>,
    id: usize,
    content: Vec<u8>,
    entropy: Entropy,
}

impl Dictionary {
    pub fn none() -> Dictionary {
        Dictionary {
            bytes: Vec::new(),
            id: 0,
            content: Vec::new(),
            entropy: Entropy { huffman: None, tables: None, recent: [1, 4, 8] },
        }
    }

    /// Only content.
    pub fn raw(content: &[u8]) -> Dictionary {
        Dictionary { bytes: content.to_vec(), content: content.to_vec(), ..Dictionary::none() }
    }

    /// One with tables, or only content.
    pub fn random(random: &mut Random) -> Dictionary {
        let content = text(random);
        if content.is_empty() || random.percent(30) {
            return Dictionary { bytes: content.clone(), content, ..Dictionary::none() };
        }
        let mut own = vec![random.byte(); 1];
        own.extend(content.iter().take(random.below(60)));
        let huffman = Huffman::random(random, &own, 11);
        let Some(tree) = huffman.describe(random) else {
            return Dictionary { bytes: content.clone(), content, ..Dictionary::none() };
        };
        let bits = random.within(1, 31);
        // 0 stands for none, and the reference decoder takes that too.
        let id = if random.percent(5) { 0 } else { random.within(1, 1 << bits) };
        let mut bytes = [0xec30_a437_usize, id].map(|field| little(field, 4)).concat();
        bytes.extend(tree);
        let table = |kind: &Kind| {
            let used: Vec<usize> = (0..random.within(1, 8)).map(|_| random.below(kind.codes)).collect();
            let (accuracy, points) = distribution(random, &used, kind.codes, kind.longest);
            (Table::new(accuracy, &points), describe(accuracy, &points))
        };
        // Here offsets come first, and literals lengths last.
        let [(literals, first), (offsets, second), (matches, third)] = KINDS.each_ref().map(table);
        bytes.extend([second, third, first].concat());
        let recent = [0; 3].map(|_| random.within(1, content.len()));
        bytes.extend(recent.map(|offset| little(offset, 4)).concat());
        bytes.extend(&content);
        let entropy = Entropy { huffman: Some(huffman), tables: Some([literals, offsets, matches]), recent };
        Dictionary { bytes, id, content, entropy }
    }
}

/// A number in `count` bytes, "little-endian".
fn little(number: usize, count: usize) -> Vec<u8> {
    number.to_le_bytes()[..count].to_vec()
}

// ---- Frames (§3.1) ----

/// A frame, with what it decodes to, unless something in it is wrong.
pub struct Frame {
    pub bytes: Vec<u8>,
    pub content: Option<Vec<u8>>,
}

/// A frame of some blocks, or a skippable one.
pub fn frame(random: &mut Random, dictionary: &Dictionary) -> Frame {
    if random.percent(2) {
        let data = text(random);
        let magic = 0x184d_2a50 + random.below(16);
        let bytes = [little(magic, 4), little(data.len(), 4), data].concat();
        return Frame { bytes, content: Some(Vec::new()) };
    }
    let total = match random.below(100) {
        0..95 => {
            let end = *random.pick(&[1, 5, 60, 600, 4_000]);
            random.below(end)
        }
        95..99 => random.below(40_000),
        _ => random.within(100_000, 300_000),
    };
    let is_single = random.percent(30);
    // Most windows are small, so that offsets get to their ends.
    let descriptor = if random.percent(90) { random.below(4 << 3) } else { random.below(17 << 3) };
    let base = 1024 << (descriptor >> 3);
    let window = if is_single { total } else { base + base / 8 * (descriptor & 7) };
    let mut writer = Writer {
        random,
        window,
        most: window.min(BLOCK),
        past: dictionary.content.clone(),
        known: dictionary.content.len(),
        entropy: dictionary.entropy.clone(),
        is_valid: true,
    };
    let bytes = writer.frame(total, is_single, descriptor, dictionary.id);
    let content = writer.past.split_off(writer.known);
    Frame { bytes, content: writer.is_valid.then_some(content) }
}

/// A sequence, with its offset as it is written.
struct Sequence {
    literals: usize,
    offset: usize,
    matched: usize,
}

struct Writer<'a> {
    random: &'a mut Random,
    window: usize,
    /// Block_Maximum_Size.
    most: usize,
    /// The content of the dictionary, and that of the frame so far.
    past: Vec<u8>,
    known: usize,
    entropy: Entropy,
    is_valid: bool,
}

impl Writer<'_> {
    /// Whether to break a rule here: once in a while, and what comes of it is not known then.
    fn breaks(&mut self) -> bool {
        let breaks = self.random.below(1_500) == 0;
        self.is_valid &= !breaks;
        breaks
    }

    fn frame(&mut self, total: usize, is_single: bool, descriptor: usize, id: usize) -> Vec<u8> {
        let has_checksum = self.random.percent(40);
        // The shortest field for the size is not the only one, but a short one has no room for a large size, nor two bytes
        // for a small one.
        let sizes: &[(usize, usize)] = match total {
            0..256 => &[(0, 1), (2, 4), (3, 8)],
            256..65_792 => &[(1, 2), (1, 2), (2, 4), (3, 8)],
            _ => &[(2, 4), (3, 8)],
        };
        let (flag, count) = *self.random.pick(sizes);
        let (flag, count) =
            if is_single || flag > 0 && self.random.percent(50) { (flag, count) } else { (0, 0) };
        let (id_flag, id_count) = match id {
            0 => *self.random.pick(&[(0, 0), (0, 0), (1, 1), (2, 2), (3, 4)]),
            1..256 => *self.random.pick(&[(0, 0), (1, 1), (2, 2), (3, 4)]),
            256..65_536 => *self.random.pick(&[(0, 0), (2, 2), (3, 4)]),
            _ => *self.random.pick(&[(0, 0), (3, 4)]),
        };
        let is_reserved = self.breaks();
        let unused = usize::from(self.random.percent(3));
        let header = flag << 6
            | usize::from(is_single) << 5
            | unused << 4
            | usize::from(is_reserved) << 3
            | usize::from(has_checksum) << 2
            | id_flag;
        let mut bytes = [little(0xfd2f_b528, 4), little(header, 1)].concat();
        if !is_single {
            bytes.extend(little(descriptor, 1));
        }
        let id = if self.breaks() { id ^ 1 } else { id };
        bytes.extend(little(id, id_count));
        let shown = if self.breaks() { total + 1 } else { total };
        bytes.extend(little(if flag == 1 { shown.saturating_sub(256) } else { shown }, count));
        loop {
            let room = total - (self.past.len() - self.known);
            let (kind, size, content) = self.block(room.min(self.most));
            let is_over = self.past.len() - self.known == total;
            let is_last = is_over && self.random.percent(85);
            let kind = if self.breaks() { 3 } else { kind };
            bytes.extend(little(size << 3 | kind << 1 | usize::from(is_last), 3));
            bytes.extend(content);
            if is_last {
                break;
            }
        }
        if has_checksum {
            let check = xxh64(&self.past[self.known..]);
            let check = if self.breaks() { check ^ 1 } else { check };
            bytes.extend(&check.to_le_bytes()[..4]);
        }
        bytes
    }

    /// A block with up to `room` bytes of content: its type, its size as the header says it, and what it has.
    fn block(&mut self, room: usize) -> (usize, usize, Vec<u8>) {
        if self.random.percent(75) {
            let start = self.past.len();
            let before = self.entropy.clone();
            let compressed = self.compressed(room);
            if (2..=self.most).contains(&compressed.len()) {
                return (2, compressed.len(), compressed);
            }
            self.past.truncate(start);
            self.entropy = before;
        }
        let size = if self.random.percent(60) { room } else { self.random.below(room + 1) };
        // A block with a byte has more than there may be when there may be nothing.
        if self.most > 0 && self.random.percent(40) {
            let byte = self.random.byte();
            self.past.extend(std::iter::repeat_n(byte, size));
            return (1, size, vec![byte]);
        }
        let size = size.min(2_000);
        let content: Vec<u8> = (0..size).map(|_| self.random.byte()).collect();
        self.past.extend(&content);
        (0, size, content)
    }

    /// A compressed block (§3.1.1.3).
    fn compressed(&mut self, room: usize) -> Vec<u8> {
        let end = self.past.len() + room;
        // The reference decoder drops the dictionary here when all of the window is decoded, which is a byte too soon by the text.
        let decoded = self.past.len() - self.known;
        let has_dictionary = decoded < self.window;
        let letters: Vec<u8> =
            (0..*self.random.pick(&[1, 2, 3, 6, 20, 100, 300])).map(|_| self.random.byte()).collect();
        let mut count = *self.random.pick(&[0, 1, 1, 2, 5, 20, 100, 400]);
        // So many that their number takes three bytes.
        let is_long = room > 100_000 && self.random.percent(30);
        if is_long {
            count = self.random.within(0x7f00, 0x8100);
        }
        let (mut literals, mut sequences) = (Vec::new(), Vec::new());
        for _ in 0..count {
            let left = end - self.past.len();
            if left < 4 {
                break;
            }
            let first = usize::from(self.past.is_empty());
            let long = if is_long { 0 } else { *self.random.pick(&[0, 0, 1, 5, 40, 3_000, 70_000]) };
            let size = self.random.within(first, long.max(first)).min(left - 3);
            for _ in 0..size {
                let letter = *self.random.pick(&letters);
                literals.push(letter);
                self.past.push(letter);
            }
            let long = if is_long { 3 } else { *self.random.pick(&[3, 6, 40, 40, 3_000, 70_000]) };
            let matched = self.random.within(3, long).min(end - self.past.len());
            let (offset, distance) = self.offset(size, has_dictionary);
            let from = self.past.len() - distance;
            (from..from + matched).for_each(|i| self.past.push(self.past[i]));
            sequences.push(Sequence { literals: size, offset, matched });
        }
        let most = *self.random.pick(&[1, 1, 10, 100, 3_000, 140_000]);
        let more = self.random.below(most).min(end - self.past.len());
        let trailing: Vec<u8> = (0..more).map(|_| *self.random.pick(&letters)).collect();
        self.past.extend(&trailing);
        literals.extend(trailing);
        let mut block = self.literals(&literals);
        block.extend(self.sequences(&sequences));
        block
    }

    /// An offset after a sequence's literals, as it is written and as it is (§3.1.1.5).
    fn offset(&mut self, literals: usize, has_dictionary: bool) -> (usize, usize) {
        let decoded = self.past.len() - self.known;
        // The dictionary is there "as long as the amount of data decoded from this frame is less than or equal to
        // Window_Size" (§5).
        let reach =
            if decoded <= self.window && has_dictionary { self.past.len() } else { decoded.min(self.window) };
        let [first, second, third] = self.entropy.recent;
        if self.random.percent(45) {
            let value = self.random.within(1, 3);
            let distance = match value + usize::from(literals == 0) {
                1 => first,
                2 => second,
                3 => third,
                _ => first - 1,
            };
            if (1..=reach).contains(&distance) {
                self.entropy.recent = match value + usize::from(literals == 0) {
                    1 => [first, second, third],
                    2 => [second, first, third],
                    _ => [distance, first, second],
                };
                return (value, distance);
            }
        }
        let distance = match self.random.below(10) {
            0 => reach,
            1..5 => self.random.within(1, reach.min(16)),
            _ => self.random.within(1, reach),
        };
        self.entropy.recent = [distance, first, second];
        let written = if self.breaks() { reach + 1 } else { distance };
        (written + 3, distance)
    }

    /// The Literals_Section (§3.1.1.3.1).
    fn literals(&mut self, literals: &[u8]) -> Vec<u8> {
        let size = literals.len();
        let is_one = literals.windows(2).all(|two| two[0] == two[1]);
        if size < 1 << 18 && self.random.percent(65) {
            let huffman = match &self.entropy.huffman {
                Some(huffman) if huffman.has(literals) && self.random.percent(70) => (huffman.clone(), None),
                _ => {
                    let huffman = Huffman::random(self.random, literals, 11);
                    match huffman.describe(self.random) {
                        Some(tree) => (huffman, Some(tree)),
                        None => return self.plain(literals, is_one),
                    }
                }
            };
            if let Some(section) = self.coded(literals, &huffman.0, huffman.1.as_deref()) {
                self.entropy.huffman = Some(huffman.0);
                return section;
            }
        }
        self.plain(literals, is_one)
    }

    /// A Compressed_Literals_Block, or without a tree a Treeless_Literals_Block, unless its sizes are too large.
    fn coded(&mut self, literals: &[u8], huffman: &Huffman, tree: Option<&[u8]>) -> Option<Vec<u8>> {
        let size = literals.len();
        let is_single = size < 6 || size < 1024 && self.random.percent(50);
        let mut content = tree.unwrap_or_default().to_vec();
        if is_single {
            content.extend(huffman.stream(literals));
        } else {
            // The last one may have none.
            let each = size.div_ceil(4);
            let part = |i: usize| &literals[(i * each).min(size)..((i + 1) * each).min(size)];
            let streams = [0, 1, 2, 3].map(|i| huffman.stream(part(i)));
            for stream in &streams[..3] {
                content.extend(u16::try_from(stream.len()).ok()?.to_le_bytes());
            }
            content.extend(streams.concat());
        }
        // How many bits each of the two sizes has, and how many bytes the header.
        let most = size.max(content.len());
        let formats: Vec<(usize, usize, usize)> = [(0, 10, 3), (1, 10, 3), (2, 14, 4), (3, 18, 5)]
            .into_iter()
            .filter(|(format, bits, _)| (*format == 0) == is_single && most < 1 << bits)
            .collect();
        if formats.is_empty() {
            return None;
        }
        let (format, bits, count) = *self.random.pick(&formats);
        let kind = if tree.is_some() { 2 } else { 3 };
        let compressed = if self.breaks() { content.len() + 1 } else { content.len() };
        let header = kind | format << 2 | size << 4 | compressed << (4 + bits);
        Some([little(header, count), content].concat())
    }

    /// A Raw_Literals_Block or an RLE_Literals_Block.
    fn plain(&mut self, literals: &[u8], is_one: bool) -> Vec<u8> {
        let size = literals.len();
        let is_repeated = is_one && self.random.percent(50);
        let kind = usize::from(is_repeated);
        let content =
            if is_repeated { vec![literals.first().copied().unwrap_or(7)] } else { literals.to_vec() };
        // How many bits come before the size, how many it has, and how many bytes that takes.
        let formats: Vec<(usize, usize, usize, usize)> =
            [(0, 3, 5, 1), (2, 3, 5, 1), (1, 4, 12, 2), (3, 4, 20, 3)]
                .into_iter()
                .filter(|(_, _, bits, _)| size < 1 << bits)
                .collect();
        let (format, before, _, count) = *self.random.pick(&formats);
        // The higher bit of a format that has one bit is the lowest one of the size.
        let format = if before == 3 { 0 } else { format };
        [little(kind | format << 2 | size << before, count), content].concat()
    }

    /// The Sequences_Section (§3.1.1.3.2).
    fn sequences(&mut self, sequences: &[Sequence]) -> Vec<u8> {
        let count = sequences.len();
        let mut section = match count {
            0..128 if !self.random.percent(5) => little(count, 1),
            0..0x7f00 => [little(128 + (count >> 8), 1), little(count & 255, 1)].concat(),
            _ => [little(255, 1), little(count - 0x7f00, 2)].concat(),
        };
        if sequences.is_empty() {
            return section;
        }
        // The code, the extra bits and their number, of each symbol of each sequence.
        let split = |length: usize, codes: &[(usize, usize)], single: usize| match codes
            .iter()
            .rposition(|(first, _)| *first <= length)
        {
            Some(code) => (single + code, length - codes[code].0, codes[code].1),
            None => (length, 0, 0),
        };
        let symbols: Vec<[(usize, usize, usize); 3]> = sequences
            .iter()
            .map(|Sequence { literals, offset, matched }| {
                let (code, extra, bits) = split(*matched, &MATCH_LENGTHS, 32);
                [
                    split(*literals, &LITERALS_LENGTHS, 16),
                    (log(*offset), offset - (1 << log(*offset)), log(*offset)),
                    // The first ones stand for three more than their number.
                    (if bits == 0 { code - 3 } else { code }, extra, bits),
                ]
            })
            .collect();
        let mut modes = Vec::new();
        let mut descriptions = Vec::new();
        let mut tables = Vec::new();
        for (i, kind) in KINDS.iter().enumerate() {
            let mut used: Vec<usize> = symbols.iter().map(|of| of[i].0).collect();
            used.sort_unstable();
            used.dedup();
            let before = self.entropy.tables.as_ref().map(|tables| &tables[i]);
            let repeated = before.filter(|table| used.iter().all(|symbol| table.has(*symbol)));
            let predefined = Table::new(kind.default.0, kind.default.1);
            let (mode, table, description) = match (self.random.below(4), repeated) {
                (0, _) if used.iter().all(|symbol| predefined.has(*symbol)) => (0, predefined, Vec::new()),
                (1, _) if used.len() == 1 => (1, Table::single(used[0]), little(used[0], 1)),
                (3, Some(table)) => (3, table.clone(), Vec::new()),
                _ => {
                    let (accuracy, points) = distribution(self.random, &used, kind.codes, kind.longest);
                    (2, Table::new(accuracy, &points), describe(accuracy, &points))
                }
            };
            modes.push(mode);
            tables.push(table);
            descriptions.extend(description);
        }
        let reserved = if self.breaks() { self.random.within(1, 3) } else { 0 };
        section.extend(little(modes[0] << 6 | modes[1] << 4 | modes[2] << 2 | reserved, 1));
        section.extend(descriptions);

        // The states, from the last sequence on, whose states nothing says.
        let mut states = vec![[0; 3]; count];
        let mut updates = vec![[(0, 0); 3]; count];
        for i in 0..3 {
            let last = symbols[count - 1][i].0;
            states[count - 1][i] = tables[i].last(self.random, last, false).unwrap_or(0);
            for n in (0..count - 1).rev() {
                let (state, value, bits) = tables[i].before(symbols[n][i].0, states[n + 1][i]);
                states[n][i] = state;
                updates[n][i] = (value, bits);
            }
        }
        let mut stream = Backward::default();
        (0..3).for_each(|i| stream.number(states[0][i], tables[i].log));
        for (n, of) in symbols.iter().enumerate() {
            // "Decoding starts by reading the Number_of_Bits required to decode offset. It does the same for Match_Length and
            // then for Literals_Length."
            [1, 2, 0].iter().for_each(|i| stream.number(of[*i].1, of[*i].2));
            if n + 1 < count {
                // "Literals_Length_State is updated, followed by Match_Length_State, and then Offset_State."
                [0, 2, 1].iter().for_each(|i| stream.number(updates[n][*i].0, updates[n][*i].1));
            }
        }
        if self.breaks() {
            stream.number(0, 1);
        }
        section.extend(stream.into_bytes());
        let [literals, offsets, matches] = &tables[..] else { return section };
        self.entropy.tables = Some([literals.clone(), offsets.clone(), matches.clone()]);
        section
    }
}

/// XXH64 with a seed of 0, by the steps of the description of the xxHash digest algorithm.
fn xxh64(data: &[u8]) -> u64 {
    const PRIMES: [u64; 5] = [
        0x9e37_79b1_85eb_ca87,
        0xc2b2_ae3d_27d4_eb4f,
        0x1656_67b1_9e37_79f9,
        0x85eb_ca77_c2b2_ae63,
        0x27d4_eb2f_1656_67c5,
    ];
    let [p1, p2, p3, p4, p5] = PRIMES;
    let round =
        |acc: u64, lane: u64| acc.wrapping_add(lane.wrapping_mul(p2)).rotate_left(31).wrapping_mul(p1);
    let (stripes, rest) = data.as_chunks::<32>();
    let mut acc = p5;
    if !stripes.is_empty() {
        let mut accs = [p1.wrapping_add(p2), p2, 0, p1.wrapping_neg()];
        for stripe in stripes {
            for (acc, lane) in accs.iter_mut().zip(stripe.as_chunks().0) {
                *acc = round(*acc, u64::from_le_bytes(*lane));
            }
        }
        let turned = accs.iter().zip([1, 7, 12, 18]).map(|(acc, by)| acc.rotate_left(by));
        acc = turned.fold(0, u64::wrapping_add);
        for one in accs {
            acc = (acc ^ round(0, one)).wrapping_mul(p1).wrapping_add(p4);
        }
    }
    acc = acc.wrapping_add(data.len() as u64);
    let (eights, rest) = rest.as_chunks();
    for lane in eights {
        acc = (acc ^ round(0, u64::from_le_bytes(*lane))).rotate_left(27).wrapping_mul(p1).wrapping_add(p4);
    }
    let (fours, rest) = rest.as_chunks();
    for lane in fours {
        let lane = u64::from(u32::from_le_bytes(*lane));
        acc = (acc ^ lane.wrapping_mul(p1)).rotate_left(23).wrapping_mul(p2).wrapping_add(p3);
    }
    for byte in rest {
        acc = (acc ^ u64::from(*byte).wrapping_mul(p5)).rotate_left(11).wrapping_mul(p1);
    }
    acc = (acc ^ acc >> 33).wrapping_mul(p2);
    acc = (acc ^ acc >> 29).wrapping_mul(p3);
    acc ^ acc >> 32
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR5: the example of §4.1.1: a symbol with the probability 5 when the accuracy log is 7 has the baselines 32, 64,
    /// 96, 0 and 16; and the first states of appendix A's table for offsets.
    #[test]
    fn states_are_those_of_the_standard() {
        let table = Table::new(7, &[5, 123]);
        let of = table.cells.iter().filter(|cell| cell.symbol == 0).map(|cell| (cell.bits, cell.base));
        assert_eq!(of.collect::<Vec<_>>(), [(5, 32), (5, 64), (5, 96), (4, 0), (4, 16)]);
        let offsets = Table::new(KINDS[1].default.0, KINDS[1].default.1);
        let first = offsets.cells[..4].iter().map(|cell| (cell.symbol, cell.bits, cell.base));
        assert_eq!(first.collect::<Vec<_>>(), [(0, 5, 0), (6, 4, 0), (9, 5, 0), (15, 5, 0)]);
    }

    /// spec 062 FR5: the codes of §4.2.1.3, table 25, and the stream of §4.2.2, table 26, with erratum 8195.
    #[test]
    fn literals_are_those_of_the_standard() {
        let huffman = Huffman::new(&[1, 2, 3, 0, 4, 4]);
        assert_eq!(huffman.codes, [(1, 0b1), (2, 0b01), (3, 0b001), (0, 0), (4, 0b0000), (4, 0b0001)]);
        assert_eq!(huffman.stream(&[0, 1, 4, 5]), [0b0000_0001, 0b0000_1101]);
    }

    /// spec 062 FR5: the values of §4.1.1, table 20: the points that are left are 156, so there are values from 0 to 157, which
    /// take 7 or 8 bits.
    #[test]
    fn values_take_the_bits_of_the_standard() {
        // 100 points for the first symbol: 101 of the values up to 257, of which there are 254 with 8 bits.
        let bytes = describe(8, &[100, 156]);
        assert_eq!(bytes[0] & 15, 3);
        let after = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], 0]) >> 4;
        assert_eq!((after & 0xff, after >> 8), (101, 255));
    }

    /// spec 062 FR5: the check values of the reference implementation for nothing and for "a".
    #[test]
    fn checksums_are_those_of_xxhash() {
        assert_eq!((xxh64(b""), xxh64(b"a")), (0xef46_db37_51d8_e999, 0xd24e_c4f1_a98c_6e5b));
    }

    /// spec 062 FR5: what is written says what it decodes to, and the same seed writes the same.
    #[test]
    fn frames_are_of_every_kind() {
        let made = |seed: u64| {
            let mut random = Random(seed);
            let dictionary = Dictionary::random(&mut random);
            frame(&mut random, &dictionary)
        };
        let frames: Vec<Frame> = (0..500).map(made).collect();
        let valid = frames.iter().filter(|frame| frame.content.is_some()).count();
        assert!((400..500).contains(&valid), "{valid}");
        assert_eq!(made(3).bytes, frames[3].bytes);
        assert!(
            frames.iter().any(|frame| frame.content.as_ref().is_some_and(|content| content.len() > 30_000))
        );
    }
}

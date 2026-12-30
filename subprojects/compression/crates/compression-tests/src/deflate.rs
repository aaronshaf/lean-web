//! DEFLATE streams that no encoder writes: blocks of every kind with random codes, most of them valid. The elements
//! follow RFC 1951, and now and then one breaks a rule of it.

use crate::bits::{Bits, Code, lengths};
use crate::random::Random;

/// "code lengths for the code length alphabet given just above, in the order" (§3.2.7).
const ORDER: [usize; 19] = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

/// The number of extra bits of each length code from 257 to 287, and of each distance code.
const LENGTH_EXTRA: [usize; 31] =
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0, 0, 0];
const DISTANCE_EXTRA: [usize; 32] =
    [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 0, 0];

/// How far a copy reaches at most, without an agreement on less.
const WINDOW: usize = 1 << 15;

/// The lengths of the fixed code for literals and lengths (§3.2.6).
fn fixed_literals() -> Vec<usize> {
    (0..288).map(|s| [8, 9, 7, 8][[144, 256, 280].iter().filter(|e| s >= **e).count()]).collect()
}

/// A stream of some blocks.
pub fn stream(random: &mut Random) -> Vec<u8> {
    let mut bits = Bits::default();
    let mut size = 0;
    let blocks = random.within(1, 4);
    for block in 1..=blocks {
        bits.bit(block == blocks);
        block_of(random, &mut bits, &mut size, WINDOW);
    }
    bits.into_bytes()
}

/// A block after its first bit, with codes of its own most of the time.
fn block_of(random: &mut Random, bits: &mut Bits, size: &mut usize, window: usize) {
    match random.below(10) {
        0..6 => dynamic(random, bits, size, window),
        6..8 => {
            bits.number(1, 2);
            elements(random, bits, size, &fixed_literals(), &[5; 32], window);
        }
        _ => stored(random, bits, size),
    }
}

/// The payload of a message (RFC 7692 §7.2.1) with a window, when `past` bytes are known from the messages before: some blocks, one with BFINAL
/// among them now and then, and an empty one without its last four octets. And how many bytes it says, if nothing in it is wrong.
pub fn message(random: &mut Random, past: usize, window: usize) -> (Vec<u8>, usize) {
    let mut bits = Bits::default();
    let mut known = past;
    for _ in 0..random.within(1, 3) {
        let is_last = random.percent(10);
        bits.bit(is_last);
        if random.percent(50) {
            edges(random, &mut bits, &mut known, window);
        } else {
            block_of(random, &mut bits, &mut known, window);
        }
        while is_last && !bits.is_aligned() {
            bits.bit(random.percent(50));
        }
    }
    bits.bit(random.percent(5));
    bits.number(0, 2);
    while !bits.is_aligned() {
        bits.bit(random.percent(5));
    }
    (bits.into_bytes(), known - past)
}

/// A block with the fixed codes whose copies reach the end of the window, or of what there is, and one time in twenty a byte farther. Long copies
/// come before them most of the time, until there is as much as the window has.
fn edges(random: &mut Random, bits: &mut Bits, known: &mut usize, window: usize) {
    bits.number(1, 2);
    let (literals, distances) = (Code::new(&fixed_literals()), Code::new(&[5; 32]));
    for _ in 0..random.within(1, 8) {
        literals.write(bits, usize::from(random.byte()));
        *known += 1;
    }
    let copy = |random: &mut Random, bits: &mut Bits, length: usize, distance: usize| {
        let (code, extra, count) = coded(&LENGTH_EXTRA, 3, length);
        // 258 has a code of its own.
        let (code, extra, count) = if length == 258 { (28, 0, 0) } else { (code, extra, count) };
        literals.write(bits, 257 + code);
        bits.number(extra, count);
        let (code, extra, count) = coded(&DISTANCE_EXTRA, 1, distance);
        distances.write(bits, code);
        bits.number(extra, count);
        if random.percent(30) {
            literals.write(bits, usize::from(random.byte()));
            return length + 1;
        }
        length
    };
    let full = if random.percent(70) { window + random.below(300) } else { 0 };
    while *known < full {
        let distance = random.within(1, (*known).min(window));
        *known += copy(random, bits, 258, distance);
    }
    for _ in 0..random.within(1, 6) {
        let reach = (*known).min(window);
        let distance = match random.below(20) {
            0 => reach + 1,
            1..8 => reach,
            8..12 => reach.saturating_sub(random.below(4)).max(1),
            _ => random.within(1, reach),
        };
        let length = *random.pick(&[3, 4, 10, 11, 100, 257, 258]);
        *known += copy(random, bits, length, distance.min(WINDOW));
    }
    literals.write(bits, 256);
}

/// The code of a value, and its extra bits and their number, when the values of the codes follow each other from the first one on.
fn coded(extra: &[usize], first: usize, value: usize) -> (usize, usize, usize) {
    let mut from = first;
    for (code, count) in extra.iter().enumerate() {
        if value < from + (1 << count) {
            return (code, value - from, *count);
        }
        from += 1 << count;
    }
    panic!("{value} has no code")
}

fn stored(random: &mut Random, bits: &mut Bits, size: &mut usize) {
    bits.number(0, 2);
    while !bits.is_aligned() {
        bits.bit(random.percent(50));
    }
    let length = *random.pick(&[0, 1, 2, 5, 20]);
    let other = if random.percent(97) { length } else { random.below(1 << 16) };
    bits.number(length, 16);
    bits.number(!other & 0xffff, 16);
    (0..length).for_each(|_| bits.number(usize::from(random.byte()), 8));
    *size += length;
}

fn dynamic(random: &mut Random, bits: &mut Bits, size: &mut usize, window: usize) {
    bits.number(2, 2);
    let (literal_count, distance_count) = (random.within(257, 286), random.within(1, 30));
    let used = random.within(2, 40);
    let mut literals = lengths(random, literal_count, used, 15);
    // A block needs a code for its end.
    if literals[256] == 0
        && random.percent(95)
        && let Some(other) = literals.iter().position(|length| *length > 0)
    {
        literals.swap(256, other);
    }
    let used = random.within(0, distance_count);
    let mut distances = lengths(random, distance_count, used, 15);
    if random.percent(5) {
        literals[random.below(literal_count)] = random.below(16);
    }
    if random.percent(5) {
        distances[random.below(distance_count)] = random.below(16);
    }
    let coded = repeats(random, &[&literals[..], &distances].concat());
    let mut symbols: Vec<usize> = coded.iter().map(|(symbol, ..)| *symbol).collect();
    symbols.sort_unstable();
    symbols.dedup();
    let mut code_lengths = vec![0; 19];
    for (symbol, length) in symbols.iter().zip(lengths(random, symbols.len(), symbols.len(), 7)) {
        code_lengths[*symbol] = length;
    }
    if let [only] = symbols[..] {
        code_lengths[(only + 1) % 19] = 1;
    }
    match random.below(100) {
        0..3 => code_lengths[random.below(19)] = random.below(8),
        3 => code_lengths.fill(0),
        _ => {}
    }
    let last = ORDER.iter().rposition(|symbol| code_lengths[*symbol] > 0).unwrap_or(0);
    let mut header = |count: usize| if random.percent(98) { count } else { random.below(32) };
    bits.number(header(literal_count - 257), 5);
    bits.number(header(distance_count - 1), 5);
    bits.number(last.max(3) - 3, 4);
    ORDER[..=last.max(3)].iter().for_each(|symbol| bits.number(code_lengths[*symbol], 3));
    let code = Code::new(&code_lengths);
    for (symbol, extra, count) in coded {
        code.write(bits, symbol);
        bits.number(extra, count);
    }
    elements(random, bits, size, &literals, &distances, window);
}

/// A list of lengths in the code length alphabet: symbols, each with its extra bits and their number. Runs are
/// sometimes left as they are.
fn repeats(random: &mut Random, lengths: &[usize]) -> Vec<(usize, usize, usize)> {
    let mut coded = Vec::new();
    let mut i = 0;
    while i < lengths.len() {
        let run = lengths[i..].iter().take_while(|length| **length == lengths[i]).count();
        let is_again = i > 0 && lengths[i - 1] == lengths[i];
        let (symbol, first, most, extra) = match lengths[i] {
            0 if run >= 11 => (18, 11, 138, 7),
            0 if run >= 3 => (17, 3, 10, 3),
            _ if is_again && run >= 3 => (16, 3, 6, 2),
            _ => (lengths[i], 1, 1, 0),
        };
        if symbol > 15 && random.percent(90) {
            let count = run.min(most);
            coded.push((symbol, count - first, extra));
            i += count;
        } else {
            coded.push((lengths[i], 0, 0));
            i += 1;
        }
    }
    coded
}

/// Literals and pairs, and the end of the block.
fn elements(
    random: &mut Random,
    bits: &mut Bits,
    size: &mut usize,
    literals: &[usize],
    distances: &[usize],
    window: usize,
) {
    let (literal_code, distance_code) = (Code::new(literals), Code::new(distances));
    let (literals, distances) = (literal_code.symbols(), distance_code.symbols());
    for _ in 0..random.below(60) {
        let symbol = *random.pick(&literals);
        // The end is as probable as any symbol, and would be too early most of the time.
        if symbol == 256 && random.percent(90) {
            continue;
        }
        literal_code.write(bits, symbol);
        match symbol {
            0..256 => *size += 1,
            256 => return,
            _ => {
                let extra = LENGTH_EXTRA[symbol - 257];
                bits.number(random.below(1 << extra), extra);
                if distances.is_empty() {
                    bits.number(random.below(4), 2);
                    continue;
                }
                // Most distances stay within what there is.
                let reach = 2 * usize::try_from((*size).clamp(1, window).ilog2()).unwrap_or(0);
                let near: Vec<usize> = distances.iter().copied().filter(|d| *d <= reach.max(1)).collect();
                let from = if near.is_empty() || random.percent(3) { &distances } else { &near };
                let distance = *random.pick(from);
                distance_code.write(bits, distance);
                let extra = DISTANCE_EXTRA[distance];
                bits.number(if random.percent(70) { 0 } else { random.below(1 << extra) }, extra);
            }
        }
    }
    if literal_code.has(256) {
        literal_code.write(bits, 256);
    }
}

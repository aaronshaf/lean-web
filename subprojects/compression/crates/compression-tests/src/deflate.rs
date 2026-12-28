//! DEFLATE streams that no encoder writes: blocks of every kind with random codes, most of them valid. The elements
//! follow RFC 1951, and now and then one breaks a rule of it.

use crate::random::Random;

/// Bits, packed as RFC 1951 §3.1.1 says.
#[derive(Default)]
pub struct Bits {
    bytes: Vec<u8>,
    count: usize,
}

impl Bits {
    pub fn bit(&mut self, bit: bool) {
        if self.count.is_multiple_of(8) {
            self.bytes.push(0);
        }
        if let Some(last) = self.bytes.last_mut() {
            *last |= u8::from(bit) << (self.count % 8);
        }
        self.count += 1;
    }

    /// A number in `size` bits, the least-significant one first.
    pub fn number(&mut self, value: usize, size: usize) {
        (0..size).for_each(|i| self.bit(value >> i & 1 == 1));
    }

    /// A code in `size` bits, the most-significant one first.
    pub fn code(&mut self, code: usize, size: usize) {
        (0..size).rev().for_each(|i| self.bit(code >> i & 1 == 1));
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }
}

/// A prefix code: the length and the code of each symbol, from the lengths (§3.2.2).
struct Code(Vec<(usize, usize)>);

impl Code {
    fn new(lengths: &[usize]) -> Code {
        let mut first = [0; 17];
        for length in 1..17 {
            let count = lengths.iter().filter(|l| **l == length - 1 && length > 1).count();
            first[length] = (first[length - 1] + count) << 1;
        }
        let assign = |length: &usize| {
            let code = first[*length];
            first[*length] += usize::from(*length > 0);
            (*length, code)
        };
        Code(lengths.iter().map(assign).collect())
    }

    fn write(&self, bits: &mut Bits, symbol: usize) {
        let (length, code) = self.0[symbol];
        bits.code(code, length);
    }

    /// The symbols that have a code.
    fn symbols(&self) -> Vec<usize> {
        (0..self.0.len()).filter(|s| self.0[*s].0 > 0).collect()
    }
}

/// Lengths of a complete code for `used` of `count` symbols, none longer than `longest`.
fn lengths(random: &mut Random, count: usize, used: usize, longest: usize) -> Vec<usize> {
    let mut leaves = vec![1; used.min(2)];
    while leaves.len() < used {
        let i = random.below(leaves.len());
        if leaves[i] < longest {
            leaves[i] += 1;
            leaves.push(leaves[i]);
        }
    }
    let mut free: Vec<usize> = (0..count).collect();
    let mut lengths = vec![0; count];
    for leaf in leaves {
        lengths[free.swap_remove(random.below(free.len()))] = leaf;
    }
    lengths
}

/// "code lengths for the code length alphabet given just above, in the order" (§3.2.7).
const ORDER: [usize; 19] = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

/// The number of extra bits of each length code from 257 to 287, and of each distance code.
const LENGTH_EXTRA: [usize; 31] =
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0, 0, 0];
const DISTANCE_EXTRA: [usize; 32] =
    [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 0, 0];

/// A stream of some blocks.
pub fn stream(random: &mut Random) -> Vec<u8> {
    let mut bits = Bits::default();
    let mut size = 0;
    let blocks = random.within(1, 4);
    for block in 1..=blocks {
        bits.bit(block == blocks);
        match random.below(10) {
            0..6 => dynamic(random, &mut bits, &mut size),
            6..8 => {
                bits.number(1, 2);
                let literals: Vec<usize> = (0..288)
                    .map(|s| [8, 9, 7, 8][[144, 256, 280].iter().filter(|e| s >= **e).count()])
                    .collect();
                elements(random, &mut bits, &mut size, &literals, &[5; 32]);
            }
            _ => stored(random, &mut bits, &mut size),
        }
    }
    bits.into_bytes()
}

fn stored(random: &mut Random, bits: &mut Bits, size: &mut usize) {
    bits.number(0, 2);
    while !bits.count.is_multiple_of(8) {
        bits.bit(random.percent(50));
    }
    let length = *random.pick(&[0, 1, 2, 5, 20]);
    let other = if random.percent(97) { length } else { random.below(1 << 16) };
    bits.number(length, 16);
    bits.number(!other & 0xffff, 16);
    (0..length).for_each(|_| bits.number(usize::from(random.byte()), 8));
    *size += length;
}

fn dynamic(random: &mut Random, bits: &mut Bits, size: &mut usize) {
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
    elements(random, bits, size, &literals, &distances);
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
fn elements(random: &mut Random, bits: &mut Bits, size: &mut usize, literals: &[usize], distances: &[usize]) {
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
                let reach = 2 * usize::try_from(size.max(&mut 1).ilog2()).unwrap_or(0);
                let near: Vec<usize> = distances.iter().copied().filter(|d| *d <= reach.max(1)).collect();
                let from = if near.is_empty() || random.percent(3) { &distances } else { &near };
                let distance = *random.pick(from);
                distance_code.write(bits, distance);
                let extra = DISTANCE_EXTRA[distance];
                bits.number(if random.percent(70) { 0 } else { random.below(1 << extra) }, extra);
            }
        }
    }
    if literal_code.0[256].0 > 0 {
        literal_code.write(bits, 256);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR5: the example of RFC 1951 §3.2.2, for the alphabet ABCDEFGH.
    #[test]
    fn codes_are_those_of_the_standard() {
        let code = Code::new(&[3, 3, 3, 3, 3, 2, 4, 4]);
        let codes: Vec<usize> = code.0.iter().map(|(_, code)| *code).collect();
        assert_eq!(codes, [0b010, 0b011, 0b100, 0b101, 0b110, 0b00, 0b1110, 0b1111]);
    }

    /// spec 062 FR5: codes are complete, so that a stream is wrong only where it is made so.
    #[test]
    fn random_codes_are_complete() {
        let mut random = Random(7);
        for used in 2..40 {
            let lengths = lengths(&mut random, 286, used, 15);
            let space: usize =
                lengths.iter().filter(|length| **length > 0).map(|length| 1 << (15 - length)).sum();
            assert_eq!((space, lengths.iter().filter(|length| **length > 0).count()), (1 << 15, used));
        }
    }
}

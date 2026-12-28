//! Bits and prefix codes, as DEFLATE and Brotli have them.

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

    /// How many there are.
    #[cfg(test)]
    pub fn len(&self) -> usize {
        self.count
    }

    /// Whether the last byte is full.
    pub fn is_aligned(&self) -> bool {
        self.count.is_multiple_of(8)
    }

    /// The bits of another one, after these.
    pub fn extend(&mut self, other: &Bits) {
        (0..other.count).for_each(|i| self.bit(other.bytes[i / 8] >> (i % 8) & 1 == 1));
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }
}

/// A prefix code: the length and the code of each symbol, from the lengths (§3.2.2).
pub struct Code(Vec<(usize, usize)>);

impl Code {
    pub fn new(lengths: &[usize]) -> Code {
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

    pub fn write(&self, bits: &mut Bits, symbol: usize) {
        let (length, code) = self.0[symbol];
        bits.code(code, length);
    }

    /// Whether a symbol has a code.
    pub fn has(&self, symbol: usize) -> bool {
        self.0[symbol].0 > 0
    }

    /// The symbols that have a code.
    pub fn symbols(&self) -> Vec<usize> {
        (0..self.0.len()).filter(|s| self.0[*s].0 > 0).collect()
    }
}

/// Lengths of a complete code for `used` of `count` symbols, none longer than `longest`.
pub fn lengths(random: &mut Random, count: usize, used: usize, longest: usize) -> Vec<usize> {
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

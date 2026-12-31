//! PVRTC1 (Khronos Data Format Specification, §24.2 and §24.3), read from the tables of the text and not from the Lean that it is compared with.

use super::{Decoded, Texel};

/// The weights of the second color in eighths, by two bits (table `PVRTC1ModulationWeights`).
const WEIGHTS: [u32; 4] = [0, 3, 5, 8];
const PUNCHED: [u32; 4] = [0, 4, 4, 8];

/// An image as its words.
struct Image<'a> {
    /// How many texels a word has in a row: 4, or 8 with 2 bits for each.
    side: i64,
    words: &'a [u64],
    columns: usize,
    rows: usize,
    /// After how many columns and rows the words begin again.
    period: (i64, i64),
}

/// The place of a word: the bits of its column and its row between each other, the row's first, and then what the longer side has more (§24.2.2).
fn place(x: usize, y: usize, columns: usize, rows: usize) -> usize {
    let shared = columns.min(rows).ilog2();
    let both = (0..shared).fold(0, |own, i| own | (y >> i & 1) << (2 * i) | (x >> i & 1) << (2 * i + 1));
    let more = if columns > rows { x >> shared } else { y >> shared };
    both | more << (2 * shared)
}

/// A channel of 3 or 4 bits with 5, by repeating its highest ones.
fn five(value: u64, bits: u32) -> u64 {
    match bits {
        3 => value << 2 | value >> 1,
        4 => value << 1 | value >> 3,
        _ => value,
    }
}

/// The color B or A of a word: red, green and blue with 5 bits, and the alpha with 4 (§24.2.4).
fn color(word: u64, is_second: bool) -> [u64; 4] {
    let field = |high: u32, low: u32| (word >> low) & ((1 << (high - low + 1)) - 1);
    let of = |high: u32, low: u32| five(field(high, low), high - low + 1);
    match (is_second, if is_second { field(63, 63) } else { field(47, 47) }) {
        (true, 1) => [of(62, 58), of(57, 53), of(52, 48), 15],
        (true, _) => [of(59, 56), of(55, 52), of(51, 48), 2 * field(62, 60)],
        (_, 1) => [of(46, 42), of(41, 37), of(36, 33), 15],
        _ => [of(43, 40), of(39, 36), of(35, 33), 2 * field(46, 44)],
    }
}

impl Image<'_> {
    fn word(&self, x: i64, y: i64) -> u64 {
        let (x, y) = (x.rem_euclid(self.period.0) as usize, y.rem_euclid(self.period.1) as usize);
        self.words[place(x, y, self.columns, self.rows)]
    }

    /// A texel of the image A or B with 8 bits for each channel (§24.2.4, §24.3.2): between the colors of the four words whose own places are around it.
    fn between(&self, x: i64, y: i64, is_second: bool) -> [u32; 4] {
        let (across, down) = (x - self.side / 2, y - 2);
        let (left, top) = (across.div_euclid(self.side), down.div_euclid(4));
        let (right, below) = (across.rem_euclid(self.side) as u64, down.rem_euclid(4) as u64);
        let of = |i: i64, j: i64| color(self.word(left + i, top + j), is_second);
        let (one, two, three, four) = (of(0, 0), of(1, 0), of(0, 1), of(1, 1));
        let side = self.side as u64;
        std::array::from_fn(|i| {
            let upper = one[i] * (side - right) + two[i] * right;
            let lower = three[i] * (side - right) + four[i] * right;
            let sum = upper * (4 - below) + lower * below;
            // “⌊C / 2⌋ + ⌊C / 64⌋” and “C + ⌊C / 16⌋” with 4 texels for a word, and with 8 “⌊C / 4⌋ + ⌊C / 128⌋” and “⌊C / 2⌋ + ⌊C / 32⌋”.
            let sum = sum * 8 / side;
            (if i == 3 { sum / 2 + sum / 32 } else { sum / 4 + sum / 128 }) as u32
        })
    }

    /// The weight that is stored for a texel of an image with 2 bits, if one is (§24.3.3).
    fn stored(&self, x: i64, y: i64) -> Option<u32> {
        let word = self.word(x.div_euclid(8), y.div_euclid(4));
        let (i, j) = (x.rem_euclid(8) as u32, y.rem_euclid(4) as u32);
        let bit = |at: u32| (word >> at & 1) as usize;
        if bit(32) == 0 {
            return Some(8 * bit(8 * j + i) as u32);
        }
        // The word has every second texel, two bits for each. Those whose lower bit is a flag have the upper one twice.
        let at = 8 * j + i / 2 * 2;
        let is_single = (i, j) == (0, 0) || bit(0) == 1 && (i, j) == (4, 2);
        let lower = if is_single { bit(at + 1) } else { bit(at) };
        ((i + j) % 2 == 0).then(|| WEIGHTS[2 * bit(at + 1) + lower])
    }

    /// The weight of the image B, and whether the alpha is 0 (§24.2.5, §24.3.3).
    fn modulation(&self, x: i64, y: i64) -> (u32, bool) {
        let word = self.word(x.div_euclid(self.side), y.div_euclid(4));
        let is_marked = word >> 32 & 1 == 1;
        if self.side == 4 {
            let own = (word >> (2 * (4 * (y % 4) + x % 4)) & 3) as usize;
            return if is_marked { (PUNCHED[own], own == 2) } else { (WEIGHTS[own], false) };
        }
        let beside = |i: i64, j: i64| self.stored(x + i, y + j).unwrap_or_default();
        let mean = || match (word & 1, word >> 20 & 1) {
            (0, _) => (beside(-1, 0) + beside(1, 0) + beside(0, -1) + beside(0, 1) + 2) / 4,
            (_, 1) => (beside(0, -1) + beside(0, 1)).div_ceil(2),
            _ => (beside(-1, 0) + beside(1, 0)).div_ceil(2),
        };
        (self.stored(x, y).unwrap_or_else(mean), false)
    }

    fn texel(&self, x: i64, y: i64) -> Texel {
        let ((weight, is_clear), a, b) =
            (self.modulation(x, y), self.between(x, y, false), self.between(x, y, true));
        let mut own: [u32; 4] = std::array::from_fn(|i| (a[i] * (8 - weight) + b[i] * weight) / 8);
        if is_clear {
            own[3] = 0;
        }
        own.map(|n| Some(n as f32 / 255.0))
    }
}

/// How many words an image has along each side: two at least (§24.2).
pub fn words(is_two_bits: bool, width: usize, height: usize) -> (usize, usize) {
    (width.div_ceil(if is_two_bits { 8 } else { 4 }).max(2), height.div_ceil(4).max(2))
}

/// The texels of an image, row by row. Where it is not larger than a word along a side, both colors there are those of that word, as “in modern decoder implementations” (§24.2.3).
pub fn decode(is_two_bits: bool, (width, height): (usize, usize), all: &[u64]) -> Decoded {
    let side = if is_two_bits { 8 } else { 4 };
    let own = (width.div_ceil(side), height.div_ceil(4));
    let (columns, rows) = words(is_two_bits, width, height);
    let period = (own.0 as i64, own.1 as i64);
    let image = Image { side: side as i64, words: all, columns, rows, period };
    let kind = if own == (columns, rows) { "an image" } else { "an image with words that only fill up" };
    let texel = |i: usize| image.texel((i % width) as i64, (i / width) as i64);
    Decoded { kind: kind.into(), texels: (0..width * height).map(texel).collect() }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR8: “the word at X=13, Y=2, W_13,2=54” of an image of 16 by 4 words, and every word has a place of its own.
    #[test]
    fn words_have_their_places() {
        assert_eq!(place(13, 2, 16, 4), 54);
        for (columns, rows) in [(16, 4), (4, 16), (8, 8), (2, 2), (2, 32)] {
            let mut all: Vec<usize> =
                (0..columns * rows).map(|i| place(i % columns, i / columns, columns, rows)).collect();
            all.sort();
            assert_eq!(all, (0..columns * rows).collect::<Vec<_>>());
        }
    }
}

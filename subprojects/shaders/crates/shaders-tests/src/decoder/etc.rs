//! ETC1 (Khronos Data Format Specification, §21), read from the tables of the text and not from the Lean that it is compared with.

use super::{Decoded, Texel};

/// The modifiers a and b of each table codeword (table `ETC1modifiersets`).
const MODIFIERS: [(i32, i32); 8] =
    [(2, 8), (5, 17), (9, 29), (13, 42), (18, 60), (24, 80), (33, 106), (47, 183)];

/// The texels of a block, along its rows; none where a sum of the differential mode goes below 0 or above 31, for “the behavior is undefined for all pixels in the 4×4 block” there.
/// Its first byte has the highest bits.
pub fn decode(bytes: [u8; 8]) -> Decoded {
    let block = u64::from_be_bytes(bytes);
    let field = |high: u32, low: u32| ((block >> low) & ((1 << (high - low + 1)) - 1)) as i32;
    let (is_differential, is_flipped) = (field(33, 33) == 1, field(32, 32) == 1);
    let mode = if is_differential { "differential" } else { "individual" };
    // The two colors of each channel, whose bits begin at 63, 55 and 47.
    let colors = [63, 55, 47].map(|top| {
        if !is_differential {
            return Some([field(top, top - 3) * 17, field(top - 4, top - 7) * 17]);
        }
        let (own, more) = (field(top, top - 4), field(top - 5, top - 7));
        let other = own + if more >= 4 { more - 8 } else { more };
        let wide = |n: i32| n << 3 | n >> 2;
        (0..32).contains(&other).then(|| [wide(own), wide(other)])
    });
    let [Some(red), Some(green), Some(blue)] = colors else {
        return Decoded {
            kind: "a sum beyond its range".into(),
            texels: vec![[None, None, None, Some(1.0)]; 16],
        };
    };
    let texel = |x: usize, y: usize| -> Texel {
        let half = usize::from(if is_flipped { y >= 2 } else { x >= 2 });
        let (small, large) = MODIFIERS[[field(39, 37), field(36, 34)][half] as usize];
        // The letters of the pixels go down the columns.
        let at = (4 * x + y) as u32;
        let modifier = match (field(at + 16, at + 16), field(at, at)) {
            (1, 1) => -large,
            (1, _) => -small,
            (_, 0) => small,
            _ => large,
        };
        let channel = |color: [i32; 2]| Some((color[half] + modifier).clamp(0, 255) as f32 / 255.0);
        [channel(red), channel(green), channel(blue), Some(1.0)]
    };
    Decoded { kind: mode.into(), texels: (0..16).map(|i| texel(i % 4, i / 4)).collect() }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 067 FR8: the examples of §22.1, which are blocks of ETC1 as well: (4, 11, 9) with the table 4 beside (14, 3, 8) with the table 0, and (29, 26, 8) with (−4, −3, +3) on top of each other.
    #[test]
    fn examples_of_the_text_come_out() {
        // The index of each pixel, 0 to 3 down the columns and along the rows, whose higher bit stands 16 places above the lower one.
        let spread = |index: u64| index & 1 | (index >> 1) << 16;
        let down = (0..16).fold(0, |all, i: u64| all | spread(i % 4) << i);
        let across = (0..16).fold(0, |all, i: u64| all | spread(i / 4) << i);
        let individual = 0x4E_B3_98 << 40 | 4 << 37 | down;
        let differential = (29 << 3 | 4) << 56 | (26 << 3 | 5) << 48 | (8 << 3 | 3) << 40;
        let differential = differential | 2 << 37 | 3 << 34 | 3 << 32 | across;
        let row = |block: u64, places: [usize; 4]| {
            let all = decode(block.to_be_bytes()).texels;
            places.map(|i| [0, 1, 2].map(|c| all[i][c].map(|own| (own * 255.0).round() as i32)))
        };
        assert_eq!(
            row(individual, [0, 4, 8, 12]),
            [[86, 205, 171], [128, 247, 213], [50, 169, 135], [8, 127, 93]].map(|own| own.map(Some))
        );
        assert_eq!(
            row(differential, [8, 9, 10, 11]),
            [[219, 202, 103], [248, 231, 132], [193, 176, 77], [164, 147, 48]].map(|own| own.map(Some))
        );
        assert_eq!(row(4 << 56 | 1 << 33, [0, 1, 2, 3]), [[None; 3]; 4]);
    }
}

//! The calculations to compare: every pair of edge cases, and random operands chosen where rounding is
//! hard (spec 012 FR10).

use crate::decimal::Decimal;

/// A generator of pseudo-random numbers (SplitMix64): the same seed gives the same cases everywhere.
pub struct Random(pub u64);

impl Random {
    pub fn bits(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A number below `n`.
    pub fn below(&mut self, n: u64) -> u64 {
        self.bits() % n
    }

    /// A finite Number with this biased exponent.
    fn with_exponent(&mut self, exponent: u64) -> u64 {
        (self.bits() & 0x800F_FFFF_FFFF_FFFF) | (exponent << 52)
    }

    fn finite(&mut self) -> u64 {
        let exponent = self.below(2047);
        self.with_exponent(exponent)
    }
}

/// Numbers around which something changes, without their signs.
const EDGES: &[f64] = &[
    0.0,
    5e-324,
    1e-323,
    1.5e-323,
    2.225_073_858_507_201e-308,
    f64::MIN_POSITIVE,
    1e-300,
    1e-160,
    1.5e-162,
    1e-7,
    1e-6,
    0.000_001_5,
    0.1,
    0.2,
    0.3,
    0.5,
    0.7,
    1.0 - f64::EPSILON / 2.0,
    1.0,
    1.0 + f64::EPSILON,
    1.5,
    2.0,
    3.0,
    5.0,
    7.0,
    10.0,
    123.456,
    4_294_967_295.0,
    4_294_967_296.0,
    2_147_483_648.0,
    4_503_599_627_370_495.5,
    9_007_199_254_740_991.0,
    9_007_199_254_740_992.0,
    9_007_199_254_740_994.0,
    123_456_789_012_345_680_000.0,
    1e21,
    1e22,
    1e23,
    1.3407807929942597e154,
    1e300,
    8.98846567431158e307,
    1.797_693_134_862_315_5e308,
    f64::MAX,
    f64::INFINITY,
];

/// The edge cases with both signs, and *NaN*, as bits.
fn edges() -> Vec<u64> {
    let mut all: Vec<u64> = EDGES.iter().flat_map(|x| [x.to_bits(), (-x).to_bits()]).collect();
    all.push(f64::NAN.to_bits());
    all
}

/// The edge cases, and the random ones of this seed.
pub fn cases(seed: u64, count: u64) -> Vec<String> {
    let mut lines = edge_cases();
    lines.extend(random_cases(seed, count));
    lines
}

fn is_positive(x: u64) -> bool {
    x != 0 && x < f64::INFINITY.to_bits()
}

fn edge_cases() -> Vec<String> {
    let mut lines = Vec::new();
    let edges = edges();
    // Number::exponentiate answers for 0, the infinities and *NaN* itself (§6.1.6.1.3), so `pow` is only
    // asked for the others.
    let power = |x: u64| f64::from_bits(x).is_finite() && f64::from_bits(x) != 0.0;
    for a in &edges {
        for b in &edges {
            lines.extend(["add", "sub", "mul", "div", "lt"].map(|op| format!("{op} {a:016x} {b:016x}")));
            if power(*a) && power(*b) {
                lines.push(format!("pow {a:016x} {b:016x}"));
            }
        }
    }
    lines.extend(edges.iter().filter(|x| is_positive(**x)).map(|x| format!("digits {x:016x}")));
    lines
}

/// `count` random cases of each kind.
pub fn random_cases(seed: u64, count: u64) -> Vec<String> {
    let mut random = Random(seed);
    let mut lines = Vec::new();
    for i in 0..count {
        let a = random.finite();
        let exponent = (a >> 52) & 0x7FF;
        // An operand that matters to the last bit of the result: for a sum, one of nearly the same
        // size; for a product or quotient, one that brings the result near the ends of the range.
        let near = |random: &mut Random, center: u64, spread: u64| {
            let low = center.saturating_sub(spread);
            let exponent = (low + random.below(2 * spread + 1)).min(2046);
            random.with_exponent(exponent)
        };
        let b = near(&mut random, exponent, 55);
        lines.push(format!("{} {a:016x} {b:016x}", if i % 2 == 0 { "add" } else { "sub" }));
        lines.push(format!("lt {a:016x} {b:016x}"));
        let b = random.finite();
        lines.push(format!("mul {a:016x} {b:016x}"));
        lines.push(format!("div {a:016x} {b:016x}"));
        // Products around the smallest and the largest Numbers.
        let b = near(&mut random, 1023_u64.saturating_sub(exponent), 60);
        lines.push(format!("mul {a:016x} {b:016x}"));
        let b = near(&mut random, 3069_u64.saturating_sub(exponent), 3);
        lines.push(format!("mul {a:016x} {b:016x}"));
        // Small integers, whose sums and products are exact and whose quotients repeat.
        let (m, n) = (1.0 + random.below(1000) as f64, 1.0 + random.below(1000) as f64);
        for op in ["add", "mul", "div", "pow"] {
            lines.push(format!("{op} {:016x} {:016x}", m.to_bits(), n.to_bits()));
        }
    }
    for _ in 0..count {
        let digits = 1 + random.below(40);
        let text: String = (0..digits).map(|_| char::from(b'0' + random.below(10) as u8)).collect();
        lines.push(format!("round {text} {}", random.below(700) as i64 - 370));
        // The exact middle of two neighbours, and the decimals just above and below it.
        let x = random.finite() & 0x7FFF_FFFF_FFFF_FFFF;
        let middle = Decimal::middle_above(x);
        lines.push(format!("round {} {}", middle.digits(), middle.exponent));
        let (above, below) = middle.neighbours();
        lines.push(format!("round {} {}", above.digits(), above.exponent));
        lines.push(format!("round {} {}", below.digits(), below.exponent));
    }
    for _ in 0..2 * count {
        let x = random.finite() & 0x7FFF_FFFF_FFFF_FFFF;
        let integer = (random.below(1 << 53) as f64).to_bits();
        let decimal = (random.below(1_000_000) as f64 / 1000.0).to_bits();
        lines.extend(
            [x, integer, decimal].iter().filter(|x| is_positive(**x)).map(|x| format!("digits {x:016x}")),
        );
    }
    lines
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 012 FR10: the same seed gives the same cases, another one gives others.
    #[test]
    fn cases_depend_on_the_seed_only() {
        assert_eq!(cases(1, 20), cases(1, 20));
        assert_ne!(cases(1, 20), cases(2, 20));
    }
}

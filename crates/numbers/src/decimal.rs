//! Exact decimals of binary64 values: enough to write down the middle between two Numbers.

/// A natural number times a power of ten.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decimal {
    /// The digits, the least significant first.
    reversed: Vec<u8>,
    pub exponent: i32,
}

impl Decimal {
    fn new(mut n: u64, exponent: i32) -> Decimal {
        let mut reversed = Vec::new();
        while n > 0 {
            reversed.push((n % 10) as u8);
            n /= 10;
        }
        Decimal { reversed, exponent }
    }

    fn times(&mut self, factor: u8) {
        let mut carry = 0_u16;
        for digit in &mut self.reversed {
            let product = u16::from(*digit) * u16::from(factor) + carry;
            *digit = (product % 10) as u8;
            carry = product / 10;
        }
        while carry > 0 {
            self.reversed.push((carry % 10) as u8);
            carry /= 10;
        }
    }

    /// The middle between the positive Number with these bits and the next one.
    pub fn middle_above(bits: u64) -> Decimal {
        let fraction = bits & 0x000F_FFFF_FFFF_FFFF;
        let biased = ((bits >> 52) & 0x7FF) as i32;
        // The Number is `m * 2^e`, so the middle is `(2 m + 1) * 2^(e - 1)`.
        let (m, e) = if biased == 0 { (fraction, -1074) } else { (fraction | (1 << 52), biased - 1075) };
        let mut middle = Decimal::new(2 * m + 1, 0);
        if e > 0 {
            (0..e - 1).for_each(|_| middle.times(2));
        } else {
            // `2^-k` is `5^k * 10^-k`.
            (0..1 - e).for_each(|_| middle.times(5));
            middle.exponent = e - 1;
        }
        middle
    }

    /// The decimals one unit of the next place above and below.
    pub fn neighbours(&self) -> (Decimal, Decimal) {
        let mut above = self.clone();
        above.reversed.insert(0, 1);
        above.exponent -= 1;
        let mut below = self.clone();
        // One less in the last place, then a 9 after it.
        for digit in &mut below.reversed {
            if *digit > 0 {
                *digit -= 1;
                break;
            }
            *digit = 9;
        }
        below.reversed.insert(0, 9);
        below.exponent -= 1;
        (above, below)
    }

    pub fn digits(&self) -> String {
        self.reversed.iter().rev().map(|d| char::from(b'0' + d)).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 012 FR10: the middle between 1 and the next Number is 1 + 2^-53, exactly.
    #[test]
    fn middles_are_exact() {
        let middle = Decimal::middle_above(1.0_f64.to_bits());
        let text = middle.digits();
        assert_eq!(text, "100000000000000011102230246251565404236316680908203125");
        assert_eq!(middle.exponent, -53);
        // It rounds to the even neighbour, and the decimals next to it to the nearest one.
        let parse = |d: &Decimal| format!("{}e{}", d.digits(), d.exponent).parse::<f64>().unwrap();
        let (above, below) = middle.neighbours();
        assert_eq!(parse(&middle), 1.0);
        assert_eq!(parse(&above), 1.0 + f64::EPSILON);
        assert_eq!(parse(&below), 1.0);
    }

    /// spec 012 FR10: a middle between large Numbers is an integer.
    #[test]
    fn large_middles_are_integers() {
        let middle = Decimal::middle_above(9_007_199_254_740_992.0_f64.to_bits());
        assert_eq!((middle.digits().as_str(), middle.exponent), ("9007199254740993", 0));
    }
}

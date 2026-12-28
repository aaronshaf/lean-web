//! Integers of any size: the numbers of SpecTec are mathematical ones.

use std::cmp::Ordering;
use std::fmt;

/// An integer: its sign and its magnitude in base 2^32, least digit first, without leading
/// zeros; zero is not negative.
#[derive(Clone, PartialEq, Eq, Debug, Default, Hash)]
pub struct Z {
    neg: bool,
    mag: Vec<u32>,
}

impl From<i64> for Z {
    fn from(n: i64) -> Z {
        let m = n.unsigned_abs();
        Z::new(n < 0, vec![m as u32, (m >> 32) as u32])
    }
}

fn trim(mut mag: Vec<u32>) -> Vec<u32> {
    while mag.last() == Some(&0) {
        mag.pop();
    }
    mag
}

fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev()))
}

fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len().max(b.len()) + 1);
    let mut carry = 0u64;
    for i in 0..a.len().max(b.len()) {
        let s = carry + *a.get(i).unwrap_or(&0) as u64 + *b.get(i).unwrap_or(&0) as u64;
        out.push(s as u32);
        carry = s >> 32;
    }
    out.push(carry as u32);
    trim(out)
}

/// `a - b` for `a >= b`.
fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = 0i64;
    for (i, x) in a.iter().enumerate() {
        let d = *x as i64 - borrow - *b.get(i).unwrap_or(&0) as i64;
        out.push(d as u32);
        borrow = (d < 0) as i64;
    }
    trim(out)
}

impl Z {
    fn new(neg: bool, mag: Vec<u32>) -> Z {
        let mag = trim(mag);
        Z { neg: neg && !mag.is_empty(), mag }
    }

    pub fn zero() -> Z {
        Z::default()
    }

    pub fn is_zero(&self) -> bool {
        self.mag.is_empty()
    }

    pub fn is_neg(&self) -> bool {
        self.neg
    }

    pub fn is_one(&self) -> bool {
        !self.neg && self.mag == [1]
    }

    pub fn abs(&self) -> Z {
        Z { neg: false, mag: self.mag.clone() }
    }

    pub fn neg(&self) -> Z {
        Z::new(!self.neg, self.mag.clone())
    }

    pub fn add(&self, o: &Z) -> Z {
        if self.neg == o.neg {
            return Z::new(self.neg, add_mag(&self.mag, &o.mag));
        }
        match cmp_mag(&self.mag, &o.mag) {
            Ordering::Less => Z::new(o.neg, sub_mag(&o.mag, &self.mag)),
            _ => Z::new(self.neg, sub_mag(&self.mag, &o.mag)),
        }
    }

    pub fn sub(&self, o: &Z) -> Z {
        self.add(&o.neg())
    }

    pub fn mul(&self, o: &Z) -> Z {
        let mut out = vec![0u32; self.mag.len() + o.mag.len() + 1];
        for (i, x) in self.mag.iter().enumerate() {
            let mut carry = 0u64;
            for (j, y) in o.mag.iter().enumerate() {
                let t = *x as u64 * *y as u64 + out[i + j] as u64 + carry;
                out[i + j] = t as u32;
                carry = t >> 32;
            }
            out[i + o.mag.len()] = carry as u32;
        }
        Z::new(self.neg != o.neg, out)
    }

    /// The quotient and the remainder, rounding towards zero.
    pub fn div_rem(&self, o: &Z) -> (Z, Z) {
        assert!(!o.is_zero(), "division by zero");
        let mut quot = vec![0u32; self.mag.len()];
        let mut rem: Vec<u32> = Vec::new();
        for i in (0..self.mag.len()).rev() {
            for bit in (0..32).rev() {
                let mut carry = (self.mag[i] >> bit) & 1;
                for d in rem.iter_mut() {
                    let next = *d >> 31;
                    *d = (*d << 1) | carry;
                    carry = next;
                }
                if carry != 0 {
                    rem.push(carry);
                }
                if cmp_mag(&rem, &o.mag) != Ordering::Less {
                    rem = sub_mag(&rem, &o.mag);
                    quot[i] |= 1 << bit;
                }
            }
        }
        (Z::new(self.neg != o.neg, quot), Z::new(self.neg, rem))
    }

    pub fn pow(&self, mut e: u32) -> Z {
        let (mut base, mut out) = (self.clone(), Z::from(1));
        while e > 0 {
            if e & 1 == 1 {
                out = out.mul(&base);
            }
            base = base.mul(&base);
            e >>= 1;
        }
        out
    }

    /// The digits of `s` in `radix`, underscores left out.
    pub fn parse(s: &str, radix: u32) -> Z {
        s.chars().filter(|c| *c != '_').fold(Z::zero(), |n, c| {
            let d = c.to_digit(radix).expect("a digit");
            n.mul(&Z::from(radix as i64)).add(&Z::from(d as i64))
        })
    }

    pub fn to_u32(&self) -> Option<u32> {
        match (self.neg, self.mag.as_slice()) {
            (_, []) => Some(0),
            (false, [n]) => Some(*n),
            _ => None,
        }
    }

    pub fn to_usize(&self) -> Option<usize> {
        self.to_u32().map(|n| n as usize)
    }

    pub fn hex(&self) -> String {
        let mut out = String::new();
        for (i, d) in self.mag.iter().rev().enumerate() {
            out += &if i == 0 { format!("{d:X}") } else { format!("{d:08X}") };
        }
        if out.is_empty() { "0".into() } else { out }
    }
}

impl PartialOrd for Z {
    fn partial_cmp(&self, o: &Z) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl Ord for Z {
    fn cmp(&self, o: &Z) -> Ordering {
        match (self.neg, o.neg) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => cmp_mag(&self.mag, &o.mag),
            (true, true) => cmp_mag(&o.mag, &self.mag),
        }
    }
}

impl fmt::Display for Z {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut mag = self.mag.clone();
        let mut parts = Vec::new();
        while !mag.is_empty() {
            let mut rem = 0u64;
            for d in mag.iter_mut().rev() {
                let t = (rem << 32) | *d as u64;
                *d = (t / 1_000_000_000) as u32;
                rem = t % 1_000_000_000;
            }
            mag = trim(mag);
            parts.push(rem);
        }
        let mut out = String::from(if self.neg { "-" } else { "" });
        match parts.pop() {
            None => out.push('0'),
            Some(first) => {
                out += &first.to_string();
                parts.iter().rev().for_each(|p| out += &format!("{p:09}"));
            }
        }
        f.write_str(&out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR1: the arithmetic the reader computes with is exact.
    #[test]
    fn integers_are_exact() {
        let big = Z::from(2).pow(128);
        assert_eq!(big.to_string(), "340282366920938463463374607431768211456");
        assert_eq!(big.hex(), format!("1{}", "0".repeat(32)));
        assert_eq!(Z::parse(&big.to_string(), 10), big);
        let (q, r) = big.sub(&Z::from(1)).div_rem(&Z::from(1_000_000_007));
        assert_eq!(q.mul(&Z::from(1_000_000_007)).add(&r), big.sub(&Z::from(1)));
        for a in -20i64..=20 {
            for b in -20i64..=20 {
                let (x, y) = (Z::from(a), Z::from(b));
                assert_eq!(x.add(&y), Z::from(a + b));
                assert_eq!(x.sub(&y), Z::from(a - b));
                assert_eq!(x.mul(&y), Z::from(a * b));
                assert_eq!(x.cmp(&y), a.cmp(&b));
                if b != 0 {
                    assert_eq!(x.div_rem(&y), (Z::from(a / b), Z::from(a % b)));
                }
            }
        }
    }
}

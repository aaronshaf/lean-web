//! Lean terms for bytes.

use std::fmt::Write as _;

/// How many items a number of `Compression.Packed` holds.
const LEAF: usize = 16;

/// The number whose bytes these are, the first one lowest, in hexadecimal digits.
fn number(bytes: &[u8]) -> String {
    let digits: String = bytes.iter().rev().map(|byte| format!("{byte:02x}")).collect();
    let digits = digits.trim_start_matches('0');
    format!("0x{}", if digits.is_empty() { "0" } else { digits })
}

/// `Compression.Packed`: items of `length` bytes in a tree with 16 of them in each leaf but the last. Both sides of a node have
/// as many leaves, or the right one has one more.
pub fn packed(bytes: &[u8], length: usize) -> String {
    fn write(bytes: &[u8], length: usize, out: &mut String, depth: usize) {
        let leaves = bytes.len().div_ceil(length * LEAF);
        if leaves <= 1 {
            let _ = write!(out, "(.leaf {})", number(bytes));
            return;
        }
        let half = leaves / 2 * LEAF;
        let indent = 2 * depth + 4;
        let _ = write!(out, "(.node {half}\n{:indent$}", "");
        write(&bytes[..half * length], length, out, depth + 1);
        let _ = write!(out, "\n{:indent$}", "");
        write(&bytes[half * length..], length, out, depth + 1);
        out.push(')');
    }
    let mut out = String::new();
    write(bytes, length, &mut out, 0);
    out
}

/// The elements of a list or an array, a line for every so many.
pub fn list<T: std::fmt::Display>(items: &[T], in_line: usize) -> String {
    let lines =
        items.chunks(in_line).map(|line| line.iter().map(ToString::to_string).collect::<Vec<_>>().join(", "));
    format!("[\n    {}]", lines.collect::<Vec<_>>().join(",\n    "))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR10, spec 003 FR8: the first item is the lowest one of the first number.
    #[test]
    fn items_are_packed_lowest_first() {
        assert_eq!(packed(&[1, 2, 0], 1), "(.leaf 0x201)");
        assert_eq!(packed(&[0], 1), "(.leaf 0x0)");
        let mut bytes = vec![0; 3 * LEAF * 2];
        bytes[0] = 1;
        bytes[2 * LEAF] = 2;
        bytes[4 * LEAF + 3] = 3;
        assert_eq!(
            packed(&bytes, 2),
            "(.node 16\n    (.leaf 0x1)\n    (.node 16\n      (.leaf 0x2)\n      (.leaf 0x3000000)))"
        );
        assert_eq!(list(&[1, 2, 3], 2), "[\n    1, 2,\n    3]");
    }
}

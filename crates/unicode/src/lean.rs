//! Lean terms for sets of code points and for maps from code points (`EcmaEngine.Unicode`).
//!
//! Large tables are packed: a natural number holds many items of 21 bits, as many as the last code point
//! needs, the first one lowest. A tree with a constructor for every entry would take Lean fifteen times
//! as long and as much space.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::read::Range;

/// How many bits an item has.
const BITS: usize = 21;
/// How many entries or intervals one number holds at most.
const CHUNK: usize = 16;

/// A balanced search tree of the intervals, `EcmaEngine.Unicode.Ranges`.
pub fn ranges(ranges: &[Range]) -> String {
    let mut out = String::new();
    tree(ranges, &mut out, 0);
    out
}

fn tree(ranges: &[Range], out: &mut String, depth: usize) {
    if ranges.is_empty() {
        out.push_str(".leaf");
        return;
    }
    let middle = ranges.len() / 2;
    let (low, high) = ranges[middle];
    if depth > 0 {
        out.push('(');
    }
    let _ = write!(out, ".node {low:#x} {high:#x}\n{:indent$}", "", indent = 2 * depth + 4);
    tree(&ranges[..middle], out, depth + 1);
    let _ = write!(out, "\n{:indent$}", "", indent = 2 * depth + 4);
    tree(&ranges[middle + 1..], out, depth + 1);
    if depth > 0 {
        out.push(')');
    }
}

/// The number that holds the items, the first one lowest, in hexadecimal.
pub fn packed(items: &[u32]) -> String {
    let mut digits = vec![0u8; (items.len() * BITS).div_ceil(4)];
    for (i, item) in items.iter().enumerate() {
        assert!(item >> BITS == 0, "{item:#x} has more than {BITS} bits");
        for bit in 0..BITS {
            if item >> bit & 1 == 1 {
                let place = i * BITS + bit;
                digits[place / 4] |= 1 << (place % 4);
            }
        }
    }
    let text: String =
        digits.iter().rev().map(|digit| char::from_digit(u32::from(*digit), 16).unwrap_or('?')).collect();
    let text = text.trim_start_matches('0');
    format!("0x{}", if text.is_empty() { "0" } else { text })
}

/// An entry of a table: its key, how many values it has, and the values.
fn entry(key: u32, values: &[u32]) -> Vec<u32> {
    let count = u32::try_from(values.len()).unwrap_or(u32::MAX);
    [key, count].into_iter().chain(values.iter().copied()).collect()
}

/// A search tree of the entries, `EcmaEngine.Unicode.Table`.
pub fn table(entries: &BTreeMap<u32, Vec<u32>>) -> String {
    fn write(entries: &[(&u32, &Vec<u32>)], out: &mut String, depth: usize) {
        if entries.len() <= CHUNK {
            let items: Vec<u32> = entries.iter().flat_map(|(key, values)| entry(**key, values)).collect();
            let _ = write!(out, "(.leaf {})", packed(&items));
            return;
        }
        let middle = entries.len() / 2;
        let indent = 2 * depth + 4;
        let _ = write!(out, "(.node {:#x}\n{:indent$}", entries[middle].0, "");
        write(&entries[..middle], out, depth + 1);
        let _ = write!(out, "\n{:indent$}", "");
        write(&entries[middle..], out, depth + 1);
        out.push(')');
    }
    let mut out = String::new();
    write(&entries.iter().collect::<Vec<_>>(), &mut out, 0);
    out
}

/// A list of numbers.
fn list(numbers: impl Iterator<Item = String>, indent: usize) -> String {
    let numbers: Vec<String> = numbers.collect();
    format!("[{}]", numbers.join(&format!(",\n{:indent$}", "")))
}

/// The intervals, packed: the first and the last code point of each.
pub fn intervals(ranges: &[Range], indent: usize) -> String {
    assert!(!ranges.contains(&(0, 0)), "an interval of U+0000 alone looks like the end of the data");
    let items =
        |chunk: &[Range]| packed(&chunk.iter().flat_map(|(low, high)| [*low, *high]).collect::<Vec<_>>());
    list(ranges.chunks(CHUNK).map(items), indent)
}

/// Sequences of code points, packed as entries: the first code point is the key and the others are the values.
pub fn sequences<'a>(sequences: impl Iterator<Item = &'a Vec<u32>>, indent: usize) -> String {
    let entries: Vec<Vec<u32>> = sequences.map(|sequence| entry(sequence[0], &sequence[1..])).collect();
    list(entries.chunks(CHUNK).map(|chunk| packed(&chunk.concat())), indent)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 012 FR6: the tree has every interval once, in order.
    #[test]
    fn writes_a_balanced_tree() {
        let out = ranges(&[(1, 2), (4, 4), (6, 9)]);
        let flat: Vec<&str> = out.split_whitespace().collect();
        assert_eq!(flat.join(" "), ".node 0x4 0x4 (.node 0x1 0x2 .leaf .leaf) (.node 0x6 0x9 .leaf .leaf)");
    }

    /// spec 012 FR6: items are digits of 21 bits, the first one lowest.
    #[test]
    fn packs_items() {
        assert_eq!(packed(&[]), "0x0");
        assert_eq!(packed(&[5]), "0x5");
        assert_eq!(packed(&[0x10_FFFF, 1]), "0x30ffff");
        assert_eq!(packed(&[1, 0, 1]), format!("{:#x}", 1u64 | 1 << 42));
        assert_eq!(packed(&[7, 0]), "0x7");
    }

    /// spec 012 FR6: a table with more entries than one number holds is split in the middle, and the key of a node is the
    /// first one on its right.
    #[test]
    fn writes_a_table() {
        let entries: BTreeMap<u32, Vec<u32>> = (1..=17).map(|key| (key, vec![key + 1])).collect();
        let out = table(&entries);
        assert!(out.starts_with("(.node 0x9\n"), "{out}");
        assert_eq!(out.matches(".leaf").count(), 2);
        let one = BTreeMap::from([(0x41, vec![0x61])]);
        assert_eq!(table(&one), format!("(.leaf {})", packed(&[0x41, 1, 0x61])));
    }

    /// spec 012 FR6: a set as intervals, and sequences, the first code point as the key.
    #[test]
    fn writes_intervals_and_sequences() {
        assert_eq!(intervals(&[(1, 2)], 4), format!("[{}]", packed(&[1, 2])));
        assert_eq!(
            intervals(&(1..=17).map(|i| (3 * i, 3 * i + 1)).collect::<Vec<_>>(), 4).matches("0x").count(),
            2
        );
        let keycap = vec![0x23, 0xFE0F, 0x20E3];
        assert_eq!(sequences([&keycap].into_iter(), 4), format!("[{}]", packed(&[0x23, 2, 0xFE0F, 0x20E3])));
    }
}

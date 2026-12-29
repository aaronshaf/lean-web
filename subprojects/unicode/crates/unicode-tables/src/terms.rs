//! Large Lean terms whose equal parts are there once, in one version of the database and across several (spec 061 FR7): the trees that
//! have a number for each code point, and those that have one for some strings.

use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;

/// How many numbers `Unicode.Trie.leaf` has.
const NUMBERS: usize = 8;
/// How many parts a definition may have. Lean reads one with some thousands only with a larger stack.
const LARGEST: usize = 256;

/// A constructor with its numbers, and then other parts.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Part {
    head: String,
    arguments: Vec<usize>,
}

impl Part {
    /// Whether it is no longer than a name of it would be.
    fn is_small(&self) -> bool {
        self.arguments.is_empty() && self.head.len() <= 10
    }
}

/// What `Unicode.Table` says of its tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// How many bits a digit has, and how many digits a number of a leaf.
    width: usize,
    digits: usize,
    /// How many places there are, a power of 2.
    size: usize,
}

impl Shape {
    /// For numbers up to `most`.
    pub fn new(most: u32, size: usize) -> Shape {
        let width = (u32::BITS - most.max(1).leading_zeros()) as usize;
        // Compiled code is fast with numbers below 2 ^ 63. With wide digits these would have two or three and be many, so then there
        // are eight in a longer one.
        let digits = [32, 16, 8, 4].into_iter().find(|digits| digits * width < 64).unwrap_or(8);
        assert!(size.is_power_of_two() && size >= 2 * NUMBERS * digits);
        Shape { width, digits, size }
    }

    /// The table with this tree.
    pub fn table(self, root: &str) -> String {
        let Shape { width, digits, size } = self;
        let (values, half) = (1_u64 << width, size / 2);
        format!(
            "{{ width := {width}, size := {values:#x}, digits := {digits}, half := {half:#x}, root := {root} }}"
        )
    }
}

/// The parts of some terms, each after those that it has.
#[derive(Default)]
pub struct Terms {
    parts: Vec<Part>,
    known: HashMap<Part, usize>,
}

impl Terms {
    fn add(&mut self, head: String, arguments: Vec<usize>) -> usize {
        let part = Part { head, arguments };
        if let Some(&known) = self.known.get(&part) {
            return known;
        }
        self.parts.push(part.clone());
        self.known.insert(part, self.parts.len() - 1);
        self.parts.len() - 1
    }

    /// The tree of a `Unicode.Table`: these numbers, and then zeros.
    pub fn tree(&mut self, numbers: &[u32], shape: Shape) -> usize {
        assert!(numbers.len() <= shape.size);
        self.half(numbers, shape, 0, shape.size)
    }

    fn half(&mut self, numbers: &[u32], shape: Shape, first: usize, size: usize) -> usize {
        if first >= numbers.len() {
            return self.add(".all 0".to_string(), Vec::new());
        }
        if size == NUMBERS * shape.digits {
            let own: Vec<u32> =
                (first..first + size).map(|i| numbers.get(i).copied().unwrap_or_default()).collect();
            let head = if own.iter().all(|number| *number == own[0]) {
                format!(".all {}", own[0])
            } else {
                let all = own.chunks(shape.digits).map(|part| number(part.iter().map(|n| (*n, shape.width))));
                format!(".leaf {}", all.collect::<Vec<_>>().join(" "))
            };
            return self.add(head, Vec::new());
        }
        let half = size / 2;
        let (low, high) =
            (self.half(numbers, shape, first, half), self.half(numbers, shape, first + half, half));
        // The half of one number is that number all over, whatever its size.
        if low == high && self.parts[low].head.starts_with(".all") {
            return low;
        }
        self.add(".node".to_string(), vec![low, high])
    }

    /// `Unicode.Strings`: a search tree for these strings, each with its number, which is not 0.
    pub fn strings(&mut self, strings: &BTreeMap<Vec<u32>, u32>) -> usize {
        let all: Vec<(&[u32], u32)> = strings.iter().map(|(string, number)| (&string[..], *number)).collect();
        assert!(all.iter().all(|(string, number)| !string.is_empty() && *number != 0));
        self.after(&all)
    }

    /// The tree of strings that are in order and not empty.
    fn after(&mut self, strings: &[(&[u32], u32)]) -> usize {
        let groups: Vec<&[(&[u32], u32)]> = strings.chunk_by(|one, next| one.0[0] == next.0[0]).collect();
        self.search(&groups)
    }

    fn search(&mut self, groups: &[&[(&[u32], u32)]]) -> usize {
        if groups.is_empty() {
            return self.add(".none".to_string(), Vec::new());
        }
        let (below, rest) = groups.split_at(groups.len() / 2);
        let (own, above) = (rest[0], &rest[1..]);
        // The string of this code point alone is the first one of its group.
        let number = if own[0].0.len() == 1 { own[0].1 } else { 0 };
        let longer: Vec<(&[u32], u32)> =
            own.iter().filter(|(string, _)| string.len() > 1).map(|(string, n)| (&string[1..], *n)).collect();
        let arguments = vec![self.search(below), self.search(above), self.after(&longer)];
        self.add(format!(".node {:#x} {number}", own[0].0[0]), arguments)
    }

    /// The definitions of the parts that these terms have more than once, and of large ones, each after those that it uses, and then the
    /// terms.
    pub fn write(&self, roots: &[usize], prefix: &str) -> (Vec<(String, String)>, Vec<String>) {
        let mut uses = vec![0_usize; self.parts.len()];
        let mut open = roots.to_vec();
        while let Some(part) = open.pop() {
            uses[part] += 1;
            if uses[part] == 1 {
                open.extend(&self.parts[part].arguments);
            }
        }
        let mut names: HashMap<usize, String> = HashMap::new();
        let mut definitions = Vec::new();
        // How many parts the term of each has that no name stands for.
        let mut sizes = vec![0_usize; self.parts.len()];
        for (i, part) in self.parts.iter().enumerate().filter(|(i, _)| uses[*i] > 0) {
            sizes[i] = 1 + part.arguments.iter().map(|argument| sizes[*argument]).sum::<usize>();
            if uses[i] > 1 && !part.is_small() || sizes[i] > LARGEST {
                let name = format!("{prefix}{}", names.len());
                definitions.push((name.clone(), self.term(i, &names)));
                names.insert(i, name);
                sizes[i] = 0;
            }
        }
        let terms =
            roots.iter().map(|root| names.get(root).cloned().unwrap_or_else(|| self.term(*root, &names)));
        (definitions, terms.collect())
    }

    fn term(&self, part: usize, names: &HashMap<usize, String>) -> String {
        let mut out = String::new();
        self.write_part(part, names, &mut out);
        out
    }

    fn write_part(&self, part: usize, names: &HashMap<usize, String>, out: &mut String) {
        let Part { head, arguments } = &self.parts[part];
        let _ = write!(out, "({head}");
        for argument in arguments {
            out.push_str("\n  ");
            match names.get(argument) {
                Some(name) => out.push_str(name),
                None => self.write_part(*argument, names, out),
            }
        }
        out.push(')');
    }
}

/// The number whose digits these are, each with how many bits it has, the first one lowest, in hexadecimal.
pub fn number(digits: impl IntoIterator<Item = (u32, usize)>) -> String {
    let mut nibbles: Vec<u8> = Vec::new();
    let mut place = 0;
    for (digit, width) in digits {
        assert!(width >= 32 || digit >> width == 0, "{digit} has more than {width} bits");
        for bit in 0..width {
            if place % 4 == 0 {
                nibbles.push(0);
            }
            if bit < 32 && digit >> bit & 1 == 1 {
                nibbles[place / 4] |= 1 << (place % 4);
            }
            place += 1;
        }
    }
    let text: String =
        nibbles.iter().rev().map(|digit| char::from_digit(u32::from(*digit), 16).unwrap_or('?')).collect();
    let text = text.trim_start_matches('0');
    format!("0x{}", if text.is_empty() { "0" } else { text })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn flat(text: &str) -> String {
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    /// spec 061 FR1, FR7: equal parts are written once, for two tables too, and what is one number all over is one part.
    #[test]
    fn equal_parts_are_there_once() {
        let mut terms = Terms::default();
        // With 16 bits for a digit a number has eight of them, and a leaf 64.
        let shape = Shape::new(0xFFFF, 8 * 64);
        let mut numbers = vec![0; 3 * 64];
        (numbers[1], numbers[2 * 64 + 1]) = (7, 7);
        let roots = [terms.tree(&numbers, shape), terms.tree(&numbers[..64], shape)];
        let (definitions, written) = terms.write(&roots, "p");
        // The leaf is only in that part, which is there three times.
        assert_eq!(definitions.len(), 1);
        let leaf = "(.leaf 0x70000 0x0 0x0 0x0 0x0 0x0 0x0 0x0)";
        assert_eq!(flat(&definitions[0].1), format!("(.node {leaf} (.all 0))"));
        assert_eq!(flat(&written[0]), "(.node (.node p0 p0) (.all 0))");
        assert_eq!(flat(&written[1]), "(.node (.node p0 (.all 0)) (.all 0))");
        assert_eq!(
            shape.table("t"),
            "{ width := 16, size := 0x10000, digits := 8, half := 0x100, root := t }"
        );
    }

    /// spec 061 FR1: a number has as many digits as compiled code is fast with, but no fewer than four.
    #[test]
    fn numbers_of_leaves_are_short() {
        let digits = |width: u32| Shape::new(u32::MAX >> (32 - width), 1 << 21).digits;
        let all = [1, 2, 3, 4, 7, 8, 15, 16, 32].map(digits);
        assert_eq!(all, [32, 16, 16, 8, 8, 4, 4, 8, 8]);
        assert_eq!(Shape::new(0, 1 << 21), Shape::new(1, 1 << 21));
    }

    /// spec 061 FR1: a definition has no more parts than Lean reads with its usual stack.
    #[test]
    fn large_terms_are_in_several_definitions() {
        let mut terms = Terms::default();
        let numbers: Vec<u32> = (0..1 << 15).collect();
        let root = terms.tree(&numbers, Shape::new(0xFFFF, 1 << 16));
        let (definitions, written) = terms.write(&[root], "p");
        let parts = |term: &str| term.matches('(').count();
        assert!(definitions.len() > 1 && parts(&written[0]) <= LARGEST);
        assert!(definitions.iter().all(|(_, term)| parts(term) <= 2 * LARGEST), "{}", definitions.len());
        assert_eq!(definitions.iter().map(|(_, term)| term.matches(".leaf").count()).sum::<usize>(), 512);
    }

    /// spec 061 FR1: a search tree has each string's number at its last code point, and goes on from the one before.
    #[test]
    fn strings_are_in_a_search_tree() {
        let mut terms = Terms::default();
        let strings = [(vec![0x41], 1), (vec![0x41, 0x42], 2), (vec![0x43, 0x42], 2), (vec![0x44], 3)];
        let root = terms.strings(&strings.into_iter().collect());
        let (definitions, written) = terms.write(&[root], "p");
        let leaf = |head: &str| format!("({head} (.none) (.none) (.none))");
        assert_eq!(definitions.len(), 1);
        assert_eq!(flat(&definitions[0].1), leaf(".node 0x42 2"));
        let (first, last) = ("(.node 0x41 1 (.none) (.none) p0)", leaf(".node 0x44 3"));
        assert_eq!(flat(&written[0]), format!("(.node 0x43 0 {first} {last} p0)"));
    }

    /// spec 061 FR1: the first digit is the lowest one, and the widths can differ.
    #[test]
    fn numbers_have_their_first_digit_lowest() {
        assert_eq!(number([(1, 8), (2, 8)]), "0x201");
        assert_eq!(number([(1, 1), (0, 1), (3, 2), (0, 9)]), "0xd");
        assert_eq!(number([(u32::MAX, 32), (1, 33)]), "0x1ffffffff");
        assert_eq!(number([(0, 5)]), "0x0");
    }
}

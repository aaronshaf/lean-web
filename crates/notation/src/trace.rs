//! What a reading is made of (spec 010 FR3, spec 020 FR1).
//!
//! The reader gives each reading a cost, and adds to it the costs of the parts that it is put together from. A [`Cost`] keeps those parts, so
//! that from the cost of a whole sentence follows which of its words said what: the parts, each with its place, and the words around them.
//! `dictionary.rs` makes the wordings of a text from that, and prints its steps back with them. None of the reader's functions has to say what
//! it did.
//!
//! The parts are only kept while somebody asks for them ([`with_parts`]): most readings of a line are tried and thrown away.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use crate::read::Read;

/// How much of a text the phrases of a reading do not say themselves, and what the reading is made of. Two are compared by how much it is.
#[derive(Clone, Copy, Debug)]
pub struct Cost {
    much: usize,
    /// The place of its parts among those that are kept. Nothing is at 0.
    parts: u32,
}

/// What a cost can have been made of.
#[derive(Clone, Copy, Debug)]
enum Made {
    Nothing,
    /// Two costs, added in the order in which their words stand.
    Both(u32, u32),
    Part(Part),
}

/// A reading that is a part of another one: the reader that has it, its row of categories, the token where it starts, and its number there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Part {
    pub reader: usize,
    pub row: usize,
    pub at: usize,
    pub nth: usize,
}

/// What a reader had, when it is done.
pub struct Source {
    pub known: HashMap<(usize, usize), Rc<Vec<Read>>>,
    /// The reader that asked this one, if one did, and where each token comes from there. None for a word that is not in the text.
    pub asked_by: Option<usize>,
    pub origin: Vec<Option<usize>>,
}

/// All that was kept: what costs are made of, and what each reader had.
#[derive(Default)]
struct Kept {
    is_on: bool,
    made: Vec<Made>,
    sources: Vec<Option<Source>>,
}

thread_local! {
    static KEPT: RefCell<Kept> = RefCell::default();
}

/// Run something while the parts of readings are kept, which [`parts`] and [`source`] give inside of it.
pub fn with_parts<T>(run: impl FnOnce() -> T) -> T {
    KEPT.with_borrow_mut(|kept| *kept = Kept { is_on: true, made: vec![Made::Nothing], sources: vec![] });
    let out = run();
    KEPT.with_borrow_mut(|kept| *kept = Kept::default());
    out
}

/// Whether the parts are kept.
pub fn is_on() -> bool {
    KEPT.with_borrow(|kept| kept.is_on)
}

/// A number for a new reader.
pub fn reader() -> usize {
    KEPT.with_borrow_mut(|kept| {
        if kept.is_on {
            kept.sources.push(None);
        }
        kept.sources.len().saturating_sub(1)
    })
}

/// Keep what a reader has when it is done.
pub fn done(reader: usize, source: impl FnOnce() -> Source) {
    if is_on() {
        let source = source();
        KEPT.with_borrow_mut(|kept| kept.sources[reader] = Some(source));
    }
}

/// Look at what a reader had.
pub fn source<T>(reader: usize, look: impl FnOnce(&Source) -> T) -> T {
    KEPT.with_borrow(|kept| look(kept.sources[reader].as_ref().expect("the reader is done")))
}

fn keep(made: Made) -> u32 {
    KEPT.with_borrow_mut(|kept| {
        if !kept.is_on {
            return 0;
        }
        kept.made.push(made);
        u32::try_from(kept.made.len() - 1).expect("a line has fewer readings")
    })
}

/// The parts that a cost is made of, in the order in which they were added.
pub fn parts(cost: Cost) -> Vec<Part> {
    KEPT.with_borrow(|kept| {
        let mut parts = Vec::new();
        let mut open = vec![cost.parts];
        while let Some(next) = open.pop() {
            match kept.made.get(next as usize) {
                None | Some(Made::Nothing) => {}
                Some(Made::Both(a, b)) => open.extend([*b, *a]),
                Some(Made::Part(part)) => parts.push(*part),
            }
        }
        parts
    })
}

impl Cost {
    pub const NOTHING: Cost = Cost { much: 0, parts: 0 };

    pub fn of(much: usize) -> Cost {
        Cost { much, parts: 0 }
    }

    /// The same cost for the reading as one part of another one.
    pub fn as_part(self, part: Part) -> Cost {
        Cost { much: self.much, parts: keep(Made::Part(part)) }
    }
}

impl From<usize> for Cost {
    fn from(much: usize) -> Cost {
        Cost::of(much)
    }
}

impl std::ops::Add for Cost {
    type Output = Cost;

    fn add(self, other: Cost) -> Cost {
        let parts = match (self.parts, other.parts) {
            (0, one) | (one, 0) => one,
            (a, b) => keep(Made::Both(a, b)),
        };
        Cost { much: self.much + other.much, parts }
    }
}

impl std::ops::Add<usize> for Cost {
    type Output = Cost;

    fn add(self, more: usize) -> Cost {
        Cost { much: self.much + more, ..self }
    }
}

impl std::ops::Add<Cost> for usize {
    type Output = Cost;

    fn add(self, cost: Cost) -> Cost {
        cost + self
    }
}

impl std::ops::AddAssign<usize> for Cost {
    fn add_assign(&mut self, more: usize) {
        self.much += more;
    }
}

impl std::iter::Sum for Cost {
    fn sum<I: Iterator<Item = Cost>>(costs: I) -> Cost {
        costs.fold(Cost::NOTHING, |all, cost| all + cost)
    }
}

impl PartialEq for Cost {
    fn eq(&self, other: &Cost) -> bool {
        self.much == other.much
    }
}

impl Eq for Cost {}

impl PartialOrd for Cost {
    fn partial_cmp(&self, other: &Cost) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Cost {
    fn cmp(&self, other: &Cost) -> std::cmp::Ordering {
        self.much.cmp(&other.much)
    }
}

impl std::fmt::Display for Cost {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.much.fmt(f)
    }
}

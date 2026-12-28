//! Positions, regions and errors.

use std::fmt;
use std::rc::Rc;

pub type Name = Rc<str>;

/// The contents of a text literal: SpecTec's text is a sequence of bytes.
pub type Bytes = Rc<[u8]>;

/// A position: a file (its number in the list of files read, 0 for none), a line from 1 and a
/// column in bytes from 0. The order is the one of the file, then the line, then the column.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub struct Pos {
    pub file: u16,
    pub line: u32,
    pub col: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub struct Region {
    pub left: Pos,
    pub right: Pos,
}

pub const NO_REGION: Region =
    Region { left: Pos { file: 0, line: 0, col: 0 }, right: Pos { file: 0, line: 0, col: 0 } };

impl Region {
    pub fn after(self) -> Region {
        Region { left: self.right, right: self.right }
    }
    pub fn before(self) -> Region {
        Region { left: self.left, right: self.left }
    }
}

/// The smallest region around all of `regions`.
pub fn over(regions: impl IntoIterator<Item = Region>) -> Region {
    regions
        .into_iter()
        .reduce(|a, b| Region { left: a.left.min(b.left), right: a.right.max(b.right) })
        .expect("a region around nothing")
}

/// Something with the region it was read from.
#[derive(Debug)]
pub struct Ph<T> {
    pub it: T,
    pub at: Region,
}

pub type P<T> = Rc<Ph<T>>;

pub fn ph<T>(it: T, at: Region) -> P<T> {
    Rc::new(Ph { it, at })
}

#[derive(Clone, Debug)]
pub struct Id {
    pub it: Name,
    pub at: Region,
}

pub fn id(it: &str, at: Region) -> Id {
    Id { it: it.into(), at }
}

/// An error in a SpecTec text.
#[derive(Clone, Debug)]
pub struct Error {
    pub at: Region,
    pub msg: String,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Pos { file, line, col } = self.at.left;
        write!(f, "file {file}, line {line}, column {}: {}", col + 1, self.msg)
    }
}

impl std::error::Error for Error {}

pub fn error<T>(at: Region, msg: impl Into<String>) -> Result<T, Error> {
    Err(Error { at, msg: msg.into() })
}

/// The names of the files read, for printing regions. Number 0 is no file.
#[derive(Clone, Debug, Default)]
pub struct Files(pub Vec<String>);

impl Files {
    pub fn new() -> Files {
        Files(vec![String::new()])
    }

    /// `file:line.column-line.column`, the way the official tool prints a region.
    pub fn region(&self, r: Region) -> String {
        let pos = |p: Pos| format!("{}.{}", p.line, p.col + 1);
        let file = &self.0[r.left.file as usize];
        if r.left == r.right {
            format!("{file}:{}", pos(r.left))
        } else {
            format!("{file}:{}-{}", pos(r.left), pos(r.right))
        }
    }

    pub fn describe(&self, e: &Error) -> String {
        format!("{}: {}", self.region(e.at), e.msg)
    }
}

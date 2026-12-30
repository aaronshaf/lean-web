//! The code in the description of xxHash, as Lean: C with a few signs more. `x <<< s` turns a word around, `secret[8:24]` are the bytes from 8 to
//! 23, which are read as words where words are declared, a function begins with `name(u64 x):`, and `acc` belongs to several of them.

mod lean;
mod syntax;

pub use lean::{Program, Ty};
pub use syntax::{Block, Expr, Statement, blocks, constants};

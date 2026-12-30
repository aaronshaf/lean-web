#![forbid(unsafe_code)]
//! What the readers of texts share (spec 004 FR25). A reader takes a text apart into units. Whether one is done is read from
//! the repository and never from a list: something has to cite the unit, and every sentence in it that binds has to be quoted,
//! in a library or as an open point. Where a text is transcribed by hand, a mark says of a unit what does what it asks for (`marks`).

pub mod citations;
pub mod lean;
pub mod marks;
pub mod sentences;
mod tree;
mod unit;

pub use tree::{NOT_MADE, Role, Told, Tree};
pub use unit::{Inputs, Kind, Unit, inputs, read_line};

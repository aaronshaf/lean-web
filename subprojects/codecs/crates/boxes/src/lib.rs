#![forbid(unsafe_code)]
//! The syntax description language of ISO/IEC 14496-1, clause 8: classes with fields of so many bits, conditions and loops. ISO's texts about files and images say with it what
//! stands in a box, and those of AV1 do the same.
//!
//! [`read`] takes a piece of a text and gives its classes, [`lean`] writes them for `Raster.Sdl`, which reads and writes values by them, and [`texts`] has the pieces of whole
//! texts. Nothing of a piece is passed over: what is no class of the language is refused with its place.

pub mod lean;
pub mod parse;
pub mod signs;
pub mod texts;

pub use parse::{
    Argument, Call, Class, Expression, Field, Function, Item, Kind, Member, Parameter, Tag, read,
};

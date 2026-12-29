#![forbid(unsafe_code)]
#![allow(clippy::should_implement_trait, reason = "the modules are public until something uses them")]
//! Reads the text of PDFs (spec 004 FR25).

pub mod file;
pub mod filter;
pub mod font;
pub mod names;
pub mod object;
